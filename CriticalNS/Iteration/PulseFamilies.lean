module

public import CriticalNS.Correction.CellCorrections
public import CriticalNS.Correction.DampedEvolution
public import CriticalNS.Correction.PositionTails
public import CriticalNS.Correction.ProjectedGreen
public import CriticalNS.Transport.ResidualRiesz
public import CriticalNS.Vortex.ImpulsePaths
public import CriticalNS.Vortex.ResidualRotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pulse Matrix Entries, Pairwise Stresses, Drift Pairings, and Translated Extensions

Monograph chapter `CriticalNS.Iteration.PulseFamilies` consolidating 13 topological layer sections.
-/

public section
noncomputable section

section Shard_PulseEntries

/-!
Scalar components of realized pulses. Coordinate errors are retained up to the component bounds needed for interactions,
without inflating to the full Frobenius norm of the gradient.
-/

namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale
open scoped Real

variable {a l r b d A H : ℝ} {K : Hill.Kernel} {ξ : Vec}

@[expose] def entryValueCost := 6 * 3^3 + greenCost 0
@[expose] def entryFirstCost := 22 * 3^4 + greenCost 1

private theorem entryValueCost_pos : 0 < entryValueCost := by
  have h := greenCost_nonneg 0
  unfold entryValueCost
  positivity

private theorem entryFirstCost_pos : 0 < entryFirstCost := by
  have h := greenCost_nonneg 1
  unfold entryFirstCost
  positivity

private theorem component_tail (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (i : Axis) (x : Torus) :
    |periodVelocity a K ξ x i| ≤ entryValueCost * Chart.tail a 3 (flatDist x 0) := by
  have h := (green_comparison ha ha' hK hξ).component_diff i x
  have hc : |central a K (component ξ i) x| ≤
      6 * (2+K.rOut)^3 * Chart.tail a 3 (flatDist x 0) := by
    rw [central, scaled, component_average, ← rep_norm]
    exact (coord_le _ _).trans (scaled_value_bound ha hξ K _)
  have hk := K.rOut_pos
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans ?_
  rw [entryValueCost, add_mul, add_comm ((6:ℝ)*3^3 * _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (cube_tail_floor ha (small_cube_scale ha') x 3)
    (greenCost_nonneg 0)) (hc.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 2+K.rOut ≤ 3) 3) (by norm_num))
    (tail_nonneg ha _ (flatDist_nonneg _ _))

private theorem component_first_tail (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (j i : Axis) (x : Torus) :
    |partialX j (fun y => periodVelocity a K ξ y i) x| ≤
      entryFirstCost * Chart.tail a 4 (flatDist x 0) := by
  have h := (green_comparison ha ha' hK hξ).first i j (rep_mem x)
  have hi := (component_continuous ξ i).locallyIntegrable (μ := volume)
  rw [wrap_rep, scaled_deriv ((average_smooth K hi).differentiable (by simp)),
    smul_eq_mul, average_weak_partial K hi (g := partialV ξ j i) (j := j)
      (fun _ => V_weak_partial hξ i j), Real.norm_eq_abs] at h
  have hc : |a⁻¹ * average K (partialV ξ j i) (a⁻¹ • rep x)| ≤
      22 * (2+K.rOut)^4 * Chart.tail a 4 (flatDist x 0) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha), ← Real.norm_eq_abs]
    have hb : ∀ y, ‖partialV ξ j i y‖ ≤ 22 / R y^4 := fun y => by
      rw [partialV, Real.norm_eq_abs]
      exact (coord_le _ _).trans (dV_decay hξ _ (axis_norm j))
    refine (mul_le_mul_of_nonneg_left (average_decay_one_add (by norm_num : (0:ℝ) ≤ 22)
      (partial_integrable hξ j i).locallyIntegrable hb K _) (inv_pos.mpr ha).le).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), Chart.tail, rep_norm,
      show 1 + a⁻¹ * flatDist x 0 = (a+flatDist x 0)/a by field_simp]
    field_simp
  have hk := K.rOut_pos
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans ?_
  rw [entryFirstCost, add_mul, add_comm ((22:ℝ)*3^4 * _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (cube_tail_floor ha (small_cube_scale ha') x 4)
    (greenCost_nonneg 1)) (hc.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 2+K.rOut ≤ 3) 4) (by norm_num))
    (tail_nonneg ha _ (flatDist_nonneg _ _))

@[expose] def entry (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y : Torus) (A : ℝ) (i : Axis) (x : Torus) :=
  A * profile l r K ξ y x i

private theorem smooth_entry (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (y : Torus) (A : ℝ) (i : Axis) :
    SmoothScalar (entry l r K ξ y A i) :=
  (smooth_profile hl hr hk ξ y).smul A i

private theorem entry_tail (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) (i : Axis) (x : Torus) :
    |entry l r K ξ y A i x| ≤ |A| * (entryValueCost * r^3 / (r + flatDist x y/l)^3) := by
  rw [entry, abs_mul]
  refine mul_le_mul_of_nonneg_left ((component_tail (mul_pos hl hr) hr' hK hξ i
    (x-y)).trans_eq ?_) (abs_nonneg _)
  have he := tail_scale hl r (flatDist x y) 3
  rw [div_self (pow_pos hl _).ne', one_mul] at he
  rw [centered_dist, ← he, Chart.tail, ← mul_div_assoc]

private theorem entry_first_tail (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) (j i : Axis) (x : Torus) :
    |spatialD l j (entry l r K ξ y A i) x| ≤
      |A| * (entryFirstCost * r^3 / (r + flatDist x y/l)^4) := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y i
  have he : partialX j (fun z => profile l r K ξ y z i) x =
      partialX j (fun z => periodVelocity (l*r) K ξ z i) (x-y) :=
    congrArg (fun f : Slice => f x i) (partialSlice_center _ _ j)
  change |l * partialX j (fun t => A * profile l r K ξ y t i) x| ≤ _
  simp only [partialX_const_mul hs]
  rw [he, mul_left_comm, abs_mul, abs_mul, abs_of_pos hl]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (component_first_tail ha hr' hK hξ j i (x-y)) hl.le).trans_eq ?_) (abs_nonneg _)
  have hsc := tail_scale hl r (flatDist x y) 4
  rw [show l^4 / l^3 = l by field_simp] at hsc
  rw [centered_dist, mul_left_comm, ← hsc, Chart.tail, ← mul_div_assoc]

@[expose] def entryMassCost := 4 * π * entryValueCost
@[expose] def entrySlopeCost := 4 * π/3 * entryFirstCost
@[expose] def farValueCost := 2^3 * entryValueCost
@[expose] def farFirstCost := 2^4 * entryFirstCost

theorem entryMassCost_pos : 0 < entryMassCost :=
  mul_pos (by positivity) entryValueCost_pos

theorem entrySlopeCost_pos : 0 < entrySlopeCost :=
  mul_pos (by positivity) entryFirstCost_pos

theorem farValueCost_pos : 0 < farValueCost :=
  mul_pos (by positivity) entryValueCost_pos

theorem farFirstCost_pos : 0 < farFirstCost :=
  mul_pos (by positivity) entryFirstCost_pos

private theorem entry_mass_exact (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) (i : Axis) :
    mass (boxVolume l) (entry l r K ξ y A i) ≤
      entryMassCost * (|A| * r^3) * profileLog (l*r) := by
  have ha := mul_pos hl hr
  have hs := smooth_entry hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y A i
  refine (scaled_mass hl hr (abs_nonneg A) entryValueCost_pos.le hs.continuous
    (entry_tail hl hr hr' hK hξ y A i)).trans_eq ?_
  unfold entryMassCost profileLog
  ring

private theorem entry_derivative_mass_exact (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) (j i : Axis) :
    mass (boxVolume l) (spatialD l j (entry l r K ξ y A i)) ≤
      entrySlopeCost * (|A| * r^2) * (1/(l*r+1))^3 := by
  have ha := mul_pos hl hr
  have hs := smooth_entry hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y A i
  refine (scaled_gradient hl hr (abs_nonneg A) entryFirstCost_pos.le
    (spatialD_continuous hs l j) (entry_first_tail hl hr hr' hK hξ y A j i)).trans_eq ?_
  unfold entrySlopeCost
  ring

private theorem entry_mass {L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hA : |A| * r^3 ≤ H)
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L) (y : Torus) (i : Axis) :
    mass (boxVolume l) (entry l r K ξ y A i) ≤ entryMassCost * L * H := by
  have hc := entryMassCost_pos
  refine (entry_mass_exact hl hr hr' hK hξ y A i).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hc.le) hA (by positivity) (by positivity)

private theorem entry_derivative_mass (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hA : |A| * r^2 ≤ H) (y : Torus) (j i : Axis) :
    mass (boxVolume l) (spatialD l j (entry l r K ξ y A i)) ≤ entrySlopeCost * H := by
  have hc := entrySlopeCost_pos
  refine (entry_derivative_mass_exact hl hr hr' hK hξ y A j i).trans
    ((mul_le_of_le_one_right (by positivity) ?_).trans (mul_le_mul_of_nonneg_left hA hc.le))
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr
    (by linarith [mul_pos hl hr]))

private theorem entry_far (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hd : 0 < d) (hA : |A| * r^3 ≤ H)
    (y : Torus) (i : Axis) :
    FarBound (entry l r K ξ y A i) y l d (farValueCost * H / d^3) :=
  farBound_of_decay hd hr (abs_nonneg _) entryValueCost_pos.le hA
    (entry_tail hl hr hr' hK hξ y A i)

private theorem entry_far_derivative (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hd : 0 < d) (hA : |A| * r^3 ≤ H)
    (y : Torus) (j i : Axis) :
    FarBound (spatialD l j (entry l r K ξ y A i)) y l d (farFirstCost * H / d^4) :=
  farBound_of_decay hd hr (abs_nonneg _) entryFirstCost_pos.le hA
    (entry_first_tail hl hr hr' hK hξ y A j i)

/-! Invoke simultaneously the two far-field bounds and two masses required for interactions; H₃ and H₂ may come from distinct radius scales. -/
private theorem entry_bounds {H₃ H₂ L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hd : 0 < d)
    (h₃ : |A| * r^3 ≤ H₃) (h₂ : |A| * r^2 ≤ H₂)
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L) (y : Torus) (j i : Axis) :
    let f := entry l r K ξ y A i
    SmoothScalar f ∧
    FarBound f y l d (farValueCost * H₃ / d^3) ∧
    FarBound (spatialD l j f) y l d (farFirstCost * H₃ / d^4) ∧
    mass (boxVolume l) f ≤ entryMassCost * L * H₃ ∧
    mass (boxVolume l) (spatialD l j f) ≤ entrySlopeCost * H₂ := by
  have ha := mul_pos hl hr
  exact ⟨smooth_entry hl hr (by nlinarith) ξ y A i, entry_far hl hr hr' hK hξ hd h₃ y i,
    entry_far_derivative hl hr hr' hK hξ hd h₃ y j i,
    entry_mass hl hr hr' hK hξ h₃ hL hlog y i,
    entry_derivative_mass hl hr hr' hK hξ h₂ y j i⟩

end CriticalNS.Pulse

end Shard_PulseEntries

section Shard_ResidualSum

/-! Dual triangle inequality on finite sums of error distributions, without requiring each distribution to have finite norm. -/

namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate


open scoped ENNReal
variable {ι V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : V →ₗ[ℝ] E} {G H : V →ₗ[ℝ] ℝ}

private theorem dualSize_test {v : V} (hv : ‖J v‖ ≤ 1) (G : V →ₗ[ℝ] ℝ) :
    ENNReal.ofReal |G v| ≤ dualSize J G :=
  le_iSup_of_le v (le_iSup_of_le hv le_rfl)

private theorem dualSize_add (J : V →ₗ[ℝ] E) (G H : V →ₗ[ℝ] ℝ) :
    dualSize J (G + H) ≤ dualSize J G + dualSize J H := by
  refine iSup_le fun v => iSup_le fun hv => ?_
  rw [LinearMap.add_apply]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add (dualSize_test hv G) (dualSize_test hv H)

private theorem dualSize_sub (J : V →ₗ[ℝ] E) (G H : V →ₗ[ℝ] ℝ) :
    dualSize J (G - H) ≤ dualSize J G + dualSize J H := by
  rw [sub_eq_add_neg]
  refine (dualSize_add J G (-H)).trans ?_
  simp only [dualSize, LinearMap.neg_apply, abs_neg, le_refl]

private theorem dualSize_sum (J : V →ₗ[ℝ] E) (S : Finset ι) (F : ι → V →ₗ[ℝ] ℝ) :
    dualSize J (∑ i ∈ S, F i) ≤ ∑ i ∈ S, dualSize J (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dualSize]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (dualSize_add _ _ _).trans (add_le_add le_rfl ih)

theorem dualSize_sum_bound {S : Finset ι} {F : ι → V →ₗ[ℝ] ℝ} {K : ι → ℝ} {A : ℝ}
    (hn : ∀ i ∈ S, 0 ≤ K i) (h : ∀ i ∈ S, dualSize J (F i) ≤ ENNReal.ofReal (K i))
    (hs : ∑ i ∈ S, K i ≤ A) : dualSize J (∑ i ∈ S, F i) ≤ ENNReal.ofReal A := by
  refine ((dualSize_sum J S F).trans (Finset.sum_le_sum h)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg hn]
  exact ENNReal.ofReal_le_ofReal hs


end CriticalNS.Fourier

end Shard_ResidualSum

section Shard_PulsePairs

/-!
Interaction of separated pulses from Section 4. Here P and Q control amplitude times radius cubed and squared, respectively,
and L appears only where velocity mass is needed. Both pulses may have distinct radii and mollifying kernels.
-/

namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale
open scoped Real

variable {l r s b d A B P Q S L J : ℝ} {K K' : Hill.Kernel} {ξ η : Vec} {x y : Torus}

/-! A radius lower bound c/b together with the third moment yields the second moment. -/
theorem new_second_moment {c : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : c ≤ b*r)
    (h₃ : |A| * r^3 ≤ P * τ b) :
    |A| * r^2 ≤ (P/c) * b^(-(1/2:ℝ)) := by
  have ht : b * τ b = b^(-(1/2:ℝ)) := by
    rw [τ_rpow hb]
    calc
      _ = b^(1:ℝ) * b^(-(3/2:ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hb]; norm_num
  rw [← ht, div_mul_eq_mul_div, le_div_iff₀ hc]
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ |A| * r^2)).trans ?_
  convert mul_le_mul_of_nonneg_left h₃ hb.le using 1 <;> ring

private theorem new_entry_bounds (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hd : 0 < d)
    (h₃ : |A| * r^3 ≤ P * τ b) (h₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L) (x : Torus) (j i : Axis) :
    let f := entry l r K ξ x A i
    SmoothScalar f ∧
    FarBound f x l d (farValueCost * P * τ b / d^3) ∧
    FarBound (spatialD l j f) x l d (farFirstCost * P * τ b / d^4) ∧
    mass (boxVolume l) f ≤ entryMassCost * L * P * τ b ∧
    mass (boxVolume l) (spatialD l j f) ≤ entrySlopeCost * Q * b^(-(1/2:ℝ)) := by
  simpa only [mul_assoc] using entry_bounds hl hr hr' hK hξ hd h₃ h₂ hL hlog x j i

@[expose] def newPairScale (b d P Q L : ℝ) :=
  pairScale b d (2*(farValueCost*P)*(entryMassCost*L*P))
    (2*(farFirstCost*P)*(entryMassCost*L*P)) (2*(farValueCost*P)*(entrySlopeCost*Q))

private theorem new_pair (hl : 0 < l) (hb : 0 < b) (hd : 0 < d) (hsep : l*d ≤ flatDist x y)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hB₃ : |B| * s^3 ≤ P * τ b) (hB₂ : |B| * s^2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (hc : profileLog (l*s) ≤ L)
    (i k j : Axis) :
    let f := entry l r K ξ x A i
    let g := entry l s K' η y B k
    mass (boxVolume l) (f*g) + mass (boxVolume l) (spatialD l j (f*g)) ≤
      newPairScale b d P Q L := by
  have hP := nonneg_of_mul_nonneg_left ((show 0 ≤ |A| * r^3 by positivity).trans hA₃)
    (τ_pos hb)
  obtain ⟨hf, hf₀, hf₁, hfM, hfN⟩ :=
    new_entry_bounds hl hr hr' hK hξ hd hA₃ hA₂ hL ha x j i
  obtain ⟨hg, hg₀, hg₁, hgM, hgN⟩ :=
    new_entry_bounds hl hs hs' hK' hη hd hB₃ hB₂ hL hc y j k
  exact pair_integral hf hg hl hb hd (mul_nonneg farValueCost_pos.le hP)
    (mul_nonneg farFirstCost_pos.le hP) hsep hf₀ hg₀ hf₁ hg₁ hfM hgM hfN hgN

section
variable [CriticalNS.Scale.Exponents]

theorem newPairScale_le (hb : 1 ≤ b) (hP : 0 ≤ P) (hL : 0 ≤ L) (Q : ℝ) :
    newPairScale b (separation b) P Q L ≤
      (2*(farValueCost*P)*(entryMassCost*L*P) +
        2*(farFirstCost*P)*(entryMassCost*L*P) +
        2*(farValueCost*P)*(entrySlopeCost*Q)) * b^(-pairDecay) := by
  have hf := farValueCost_pos
  have hg := farFirstCost_pos
  have hm := entryMassCost_pos
  exact pairScale_le hb (by positivity) (by positivity)

/-- Scale conversion of the prior pulse is already absorbed into the amplitude B and radius s. -/
theorem prior_moments (hb : 0 < b) (hs : 0 < s) (hs₀ : s ≤ b^(-ρ_s))
    (hB : |B| * s ≤ S * √b) :
    |B| * s^3 ≤ S * (√b * b^(-(2 * ρ_s))) ∧
    |B| * s^2 ≤ S * b^smallSlopeExp := by
  have hS := nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg B) hs.le).trans hB)
    (Real.sqrt_pos.mpr hb)
  constructor
  · rw [show |B| * s^3 = |B| * s * s^2 by ring, ← mul_assoc]
    refine mul_le_mul hB ?_ (sq_nonneg _) (by positivity)
    refine (pow_le_pow_left₀ hs.le hs₀ 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hb.le]
    congr 2
    push_cast
    ring
  · rw [pow_two, ← mul_assoc]
    refine (mul_le_mul hB hs₀ hs.le (by positivity)).trans_eq ?_
    rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hb]
    unfold smallSlopeExp
    ring

private theorem prior_entry_bounds (hl : 0 < l) (hb : 0 < b)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK : K.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hs₀ : s ≤ b^(-ρ_s)) (hB : |B| * s ≤ S * √b)
    (hJ : 0 ≤ J) (hlog : profileLog (l*s) ≤ J)
    (hsep : l * separation b ≤ flatDist x y) (j i : Axis) :
    let u := entry l s K η y B i
    SmoothScalar u ∧
    NearBound u x l (separation b) (farValueCost * S * b^smallCoreExp) ∧
    NearBound (spatialD l j u) x l (separation b) (farFirstCost * S * b^smallCoreGradExp) ∧
    mass (boxVolume l) u ≤ entryMassCost * J * S * b^(-smallMassDecay) ∧
    mass (boxVolume l) (spatialD l j u) ≤ entrySlopeCost * S * b^smallSlopeExp := by
  obtain ⟨h₃,h₂⟩ := prior_moments hb hs hs₀ hB
  obtain ⟨hu, hf, hg, hm, hn⟩ :=
    entry_bounds hl hs hs' hK hη (separation_pos hb) h₃ h₂ hJ hlog y j i
  have hd : √b * b^(-(2 * ρ_s)) = b^(-smallMassDecay) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]
    unfold smallMassDecay
    ring
  rw [← mul_assoc, mul_div_assoc, (prior_core_near hb).1] at hf
  rw [← mul_assoc, mul_div_assoc, (prior_core_near hb).2] at hg
  rw [hd, ← mul_assoc] at hm
  rw [← mul_assoc] at hn
  exact ⟨hu, near_of_separated hl hsep hf, near_of_separated hl hsep hg, hm, hn⟩

@[expose] def priorPairScale (b S J P Q L : ℝ) := priorScale b
  (farValueCost*S) (farFirstCost*S) (farValueCost*P) (farFirstCost*P)
  (entryMassCost*J*S) (entrySlopeCost*S) (entryMassCost*L*P) (entrySlopeCost*Q)

private theorem prior_pair (hl : 0 < l) (hb : 0 < b) (hsep : l * separation b ≤ flatDist x y)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hs₀ : s ≤ b^(-ρ_s)) (hB : |B| * s ≤ S * √b)
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (hJ : 0 ≤ J) (hc : profileLog (l*s) ≤ J)
    (i k j : Axis) :
    let w := entry l r K ξ x A i
    let u := entry l s K' η y B k
    mass (boxVolume l) (u*w) + mass (boxVolume l) (spatialD l j (u*w)) ≤
      priorPairScale b S J P Q L := by
  have hP := nonneg_of_mul_nonneg_left ((show 0 ≤ |A| * r^3 by positivity).trans hA₃)
    (τ_pos hb)
  have hS := nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg B) hs.le).trans hB)
    (Real.sqrt_pos.mpr hb)
  obtain ⟨hw, hw₀, hw₁, hwM, hwN⟩ :=
    new_entry_bounds hl hr hr' hK hξ (separation_pos hb) hA₃ hA₂ hL ha x j i
  obtain ⟨hu, hu₀, hu₁, huM, huN⟩ :=
    prior_entry_bounds hl hb hs hs' hK' hη hs₀ hB hJ hc hsep j k
  rw [mul_div_assoc] at hw₀ hw₁
  exact prior_integral hu hw hb (mul_nonneg farValueCost_pos.le hS)
    (mul_nonneg farFirstCost_pos.le hS) (mul_nonneg farValueCost_pos.le hP)
    (mul_nonneg farFirstCost_pos.le hP) hu₀ hu₁ hw₀ hw₁ huM huN hwM hwN

theorem priorPairScale_le (hb : 1 ≤ b) (hS : 0 ≤ S) (hJ : 0 ≤ J)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (Q : ℝ) :
    priorPairScale b S J P Q L ≤
      (farValueCost*S*(entryMassCost*L*P) + farValueCost*P*(entryMassCost*J*S) +
        ((farFirstCost*S*(entryMassCost*L*P) + farValueCost*P*(entrySlopeCost*S)) +
        (farValueCost*S*(entrySlopeCost*Q) + farFirstCost*P*(entryMassCost*J*S)))) *
        b^(-smallPriorDecay) := by
  have hf := farValueCost_pos
  have hg := farFirstCost_pos
  have hm := entryMassCost_pos
  have hn := entrySlopeCost_pos
  exact priorScale_le hb (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)

end

private theorem correction_pair {u : Torus → ℝ} (hl : 0 < l) (hb : 1 ≤ b)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (x : Torus) (i j : Axis)
    (hu : SmoothScalar u) (hu₀ : ∀ t, |u t| ≤ 1) (hu₁ : ∀ t, |spatialD l j u t| ≤ 1) :
    let w := entry l r K ξ x A i
    mass (boxVolume l) (w*u) + mass (boxVolume l) (spatialD l j (w*u)) ≤
      (2 * (entryMassCost*L*P) + entrySlopeCost*Q) * b^(-(1/2:ℝ)) := by
  have hP := nonneg_of_mul_nonneg_left ((show 0 ≤ |A| * r^3 by positivity).trans hA₃)
    (τ_pos (by linarith : 0 < b))
  have hm := entryMassCost_pos
  obtain ⟨hw, _, _, hwM, hwN⟩ :=
    new_entry_bounds hl hr hr' hK hξ zero_lt_one hA₃ hA₂ hL ha x j i
  exact correction_integral hu hw hb (by positivity : 0 ≤ entryMassCost*L*P) hu₀ hu₁ hwM hwN

end CriticalNS.Pulse

end Shard_PulsePairs

section Shard_PulseStress

/-!
Estimate each tensor component together with the unique directional derivative appearing in its divergence before summing over components,
avoiding norm losses on the full third-order tensor.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real

variable {l r a A B : ℝ} {K : Hill.Kernel} {ξ : Vec} {M : TensorField}

private theorem tensor_mass_entries (hM : SmoothTensor M) (l : ℝ) :
    tensorMass (boxVolume l) M ≤ ∑ i, ∑ j, mass (boxVolume l) (M i j) := by
  have hi (i j : Axis) := integrable_abs (boxVolume l) (hM i j).continuous
  have hj (i : Axis) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  simp only [mass, ← integral_finsetSum _ (fun j _ => hi _ j),
    ← integral_finsetSum _ (fun i _ => hj i)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun i _ => hj i)) (ae_of_all _ fun x => ?_)
  have h := norm_tensorValue_entries M x
  rw [Finset.sum_comm] at h
  simpa only [Real.norm_eq_abs] using h

private theorem div_mass_entries (hl : 0 < l) (hM : SmoothTensor M) :
    physicalL1 l⁻¹ (physicalDiv l⁻¹ M) ≤
      ∑ i, ∑ j, mass (boxVolume l) (spatialD l j (M i j)) := by
  have hi (i j : Axis) := integrable_abs (boxVolume l) (spatialD_continuous (hM i j) l j)
  have hj (i : Axis) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  rw [physicalL1_boxVolume (inv_pos.mpr hl), inv_inv]
  simp only [mass, ← integral_finsetSum _ (fun j _ => hi _ j),
    ← integral_finsetSum _ (fun i _ => hj i)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun i _ => hj i)) (ae_of_all _ fun x => ?_)
  refine (norm_three_le_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [physicalDiv_apply, inv_inv, Real.norm_eq_abs]
  exact Finset.abs_sum_le_sum_abs _ _

private theorem stress_entries (hl : 0 < l) (ha : 0 ≤ a) (hM : SmoothTensor M)
    (h : ∀ i j, mass (boxVolume l) (M i j) +
      a * mass (boxVolume l) (spatialD l j (M i j)) ≤ B) :
    tensorMass (boxVolume l) M + a * physicalL1 l⁻¹ (physicalDiv l⁻¹ M) ≤ 9 * B := by
  refine (add_le_add (tensor_mass_entries hM l)
    (mul_le_mul_of_nonneg_left (div_mass_entries hl hM) ha)).trans ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  simp [Axis]
  ring

private theorem centered_mass (hl : 0 < l) (f : Torus → ℝ) (y : Torus) (A : ℝ) :
    mass (boxVolume l) (fun x => A * f (x-y)) =
      (l^3)⁻¹ * (|A| * (∫ x, |f x| ∂dx)) := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  rw [mass, integral_boxVolume hl]
  simp_rw [abs_mul, integral_const_mul, integral_sub_right_eq_self (fun x => |f x|)]

private theorem centered_slope_mass {f : Torus → ℝ} (hl : 0 < l) (hr : 0 < r) (hf : SmoothScalar f)
    (y : Torus) (A : ℝ) (j : Axis) :
    r * mass (boxVolume l) (spatialD l j (fun x => A * f (x-y))) =
      (l^3)⁻¹ * (|A| * (∫ x, |l*r * partialX j f x| ∂dx)) := by
  have he : spatialD l j (fun x => A * f (x-y)) =
      fun x => A * (l * partialX j f (x-y)) := by
    funext x
    simp only [sub_eq_add_neg, spatialD, partialX_const_mul (smooth_translate hf (-y)),
      partialX_translate]
    ring
  rw [he, centered_mass hl (fun x => l * partialX j f x)]
  simp_rw [abs_mul, abs_of_pos hl, abs_of_pos hr, integral_const_mul]
  ring

@[expose] def shiftedError (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y : Torus) (A : ℝ) : TensorField :=
  fun i j x => A^2 * periodError (l*r) K ξ i j (x-y)

theorem smooth_shiftedError (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2) (hξ : ‖ξ‖ = 1)
    (y : Torus) (A : ℝ) : SmoothTensor (shiftedError l r K ξ y A) := by
  intro i j
  have h : SmoothScalar (fun x => periodError (l*r) K ξ i j (x-y)) := by
    simpa only [sub_eq_add_neg] using
      smooth_translate (smooth_periodError (mul_pos hl hr) hk hξ i j) (-y)
  exact contDiff_const.mul h

private theorem shifted_error_sharp (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    let M := shiftedError l r K ξ y A
    tensorMass (boxVolume l) M + r * physicalL1 l⁻¹ (physicalDiv l⁻¹ M) ≤
      9 * ((l^3)⁻¹ * (A^2 * (errorValueScale (l*r) K greenCost +
        errorFirstScale (l*r) K greenCost))) := by
  have ha := mul_pos hl hr
  have hk : l*r*K.rOut < 1/2 := by nlinarith
  have h := green_comparison ha hr' hK hξ
  refine stress_entries hl hr.le (smooth_shiftedError hl hr hk hξ y A) fun i j => ?_
  have hs := smooth_periodError ha hk hξ i j
  change mass (boxVolume l) (fun x => A^2 * periodError (l*r) K ξ i j (x-y)) +
    r * mass (boxVolume l) (spatialD l j (fun x => A^2 * periodError (l*r) K ξ i j (x-y))) ≤ _
  rw [centered_mass hl, centered_slope_mass hl hr hs, abs_of_nonneg (sq_nonneg _),
    ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (h.error_value ha hk hK hξ i j) (h.error_first ha hk hK hξ i j j))
    (sq_nonneg A)) (by positivity)

@[expose] def defectSmoothingCost := 9 * (covarianceValueCost + covarianceFirstCost)
@[expose] def defectPeriodicCost := 9 * (periodValueCost greenCost + periodFirstCost greenCost)

theorem defectSmoothingCost_pos : 0 < defectSmoothingCost := by
  have hi := covarianceValueCost_nonneg
  have hj := covarianceFirstCost_pos
  unfold defectSmoothingCost
  positivity

theorem defectPeriodicCost_pos : 0 < defectPeriodicCost := by
  have hi := greenCost_nonneg 0
  have hj := greenCost_nonneg 1
  unfold defectPeriodicCost periodValueCost periodFirstCost
  positivity

private theorem shifted_error {L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hL : 1 ≤ L) (hlog : profileLog (l*r) ≤ L)
    (y : Torus) (A : ℝ) :
    let M := shiftedError l r K ξ y A
    tensorMass (boxVolume l) M + r * physicalL1 l⁻¹ (physicalDiv l⁻¹ M) ≤
      A^2 * r^3 * (defectSmoothingCost * K.rOut^2 + defectPeriodicCost * (l*r)^3 * L) := by
  have ha := mul_pos hl hr
  have h := green_comparison ha hr' hK hξ
  refine (shifted_error_sharp hl hr hr' hK hξ y A).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (h.value_scale_le ha hK hL hlog) (h.first_scale_le ha hr' hK hL hlog))
      (sq_nonneg A)) (show 0 ≤ (l^3)⁻¹ by positivity)) (show (0:ℝ) ≤ 9 by norm_num)).trans_eq ?_)
  unfold defectSmoothingCost defectPeriodicCost
  field_simp
  ring

end CriticalNS.Pulse

end Shard_PulseStress

section Shard_PulseScale

/-!
Single-pulse scalings from Section 4. Derive amplitude, velocity, derivative, and viscous prices termwise from a single third-moment bound and radius lower bound.
Only velocity mass and first moment incur logarithms.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real

variable {l r b c A P : ℝ} {K : Hill.Kernel} {ξ : Vec}

private theorem wave_price (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hmin : c ≤ b*r)
    (h₃ : |A| * r^3 ≤ P * τ b) (q : ℕ) :
    |A| * r^3 / r^q ≤ P / c^q * b^((q:ℝ)-3/2) := by
  have he := pow_le_pow_left₀ hc.le hmin q
  rw [mul_pow] at he
  have hpow : b^((q:ℝ)-3/2) = b^q * τ b := by
    rw [τ_rpow hb, sub_eq_add_neg, Real.rpow_add hb, Real.rpow_natCast]
  rw [hpow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hr _) (pow_pos hc _)]
  refine (mul_le_mul h₃ he (by positivity)
    ((by positivity : 0 ≤ |A| * r^3).trans h₃)).trans_eq ?_
  ring

private theorem wave_first_moment (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hmin : c ≤ b*r)
    (h₃ : |A| * r^3 ≤ P * τ b) : |A| * r ≤ P / c^2 * √b := by
  have h := wave_price hb hr hc hmin h₃ 2
  rw [show (2:ℕ) - (3:ℝ)/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at h
  exact le_trans (le_of_eq (by field_simp)) h

private theorem wave_amplitude (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hmin : c ≤ b*r)
    (h₃ : |A| * r^3 ≤ P * τ b) :
    |A| ≤ P / c^3 * b^((3/2:ℝ)) ∧ |A| / r ≤ P / c^4 * b^((5/2:ℝ)) := by
  have h := wave_price hb hr hc hmin h₃ 3
  have h' := wave_price hb hr hc hmin h₃ 4
  rw [show (3:ℕ) - (3:ℝ)/2 = 3/2 by norm_num] at h
  rw [show (4:ℕ) - (3:ℝ)/2 = 5/2 by norm_num] at h'
  exact ⟨le_trans (le_of_eq (by field_simp)) h, le_trans (le_of_eq (by field_simp)) h'⟩

private theorem wave_mass_scale (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (h₃ : |A| * r^3 ≤ P * τ b) (y : Torus) :
    let u := A • profile l r K ξ y
    (∫ x, ‖u x‖ ∂boxVolume l) +
      (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤
      4*π * velocityCost * P * τ b * (1 + Real.log (1/(l*r))) := by
  have ha := mul_pos hl hr
  have hm := profileLog_le ha (by linarith)
  have hn : 0 ≤ 1 + Real.log (1/(l*r)) := add_nonneg zero_le_one
    (Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith)))
  have hu := velocityCost_pos
  refine (wave_mass_moment hl hr hr' hK hξ y A).trans ?_
  rw [mul_assoc (4*π*velocityCost) P]
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by positivity)) hn)

theorem wave_gradient_scale (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hb : 0 < b) (hc : 0 < c)
    (hmin : c ≤ b*r) (h₃ : |A| * r^3 ≤ P * τ b) (y : Torus) :
    (∫ x, ‖spatialGradient l⁻¹ (A • profile l r K ξ y) x‖ ∂boxVolume l) ≤
      profileSlopeCost * (P/c) * b^(-(1/2:ℝ)) := by
  have hs := profileSlopeCost_pos
  refine (wave_gradient_mass hl hr hr' hK hξ y A).trans ?_
  rw [mul_assoc profileSlopeCost (P/c)]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_left (new_second_moment hb hc hmin h₃) hs.le)
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr
    (by linarith [mul_pos hl hr]))

theorem wave_laplacian_scale (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) ≤ 1/4)
    (hξ : ‖ξ‖ = 1) (hb : 0 < b) (hc : 0 < c)
    (hmin : c ≤ b*r) (h₃ : |A| * r^3 ≤ P * τ b) (y : Torus) :
    (∫ x, ‖physicalLaplace l⁻¹ (A • profile l r K ξ y) x‖ ∂boxVolume l) ≤
      3 * hessianConstant * (P/c^2) * √b := by
  have hs := hessianConstant_pos
  rw [mul_assoc (3 * hessianConstant)]
  exact (wave_laplacian_mass hl hr hk hξ y A).trans
    (mul_le_mul_of_nonneg_left (wave_first_moment hb hr hc hmin h₃) (by positivity))

private theorem wave_top_scale (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hb : 0 < b) (hc : 0 < c)
    (hmin : c ≤ b*r) (h₃ : |A| * r^3 ≤ P * τ b) (y x : Torus) :
    let u := A • profile l r K ξ y
    ‖u x‖ ≤ valueTailCost greenCost * (P / c^3) * b^((3/2:ℝ)) ∧
      ‖spatialGradient l⁻¹ u x‖ ≤ gradientTailCost greenCost * (P / c^4) * b^((5/2:ℝ)) := by
  obtain ⟨h₀,h₁⟩ := wave_top hl hr hr' hK hξ y A x
  obtain ⟨ha,ha'⟩ := wave_amplitude hb hr hc hmin h₃
  exact ⟨h₀.trans ((mul_le_mul_of_nonneg_left ha value_cost_pos.le).trans_eq
    (mul_assoc _ _ _).symm), h₁.trans
      ((mul_le_mul_of_nonneg_left ha' gradient_cost_pos.le).trans_eq (mul_assoc _ _ _).symm)⟩

private theorem wave_viscosity (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hb : 0 < b) (hc : 0 < c)
    (hmin : c ≤ b*r) (h₃ : |A| * r^3 ≤ P * τ b) (y : Torus) :
    let u := A • profile l r K ξ y
    let ν := b^(-(1/2:ℝ))
    ν * (∫ x, ‖physicalLaplace l⁻¹ u x‖ ∂boxVolume l) ≤
      3 * hessianConstant * (P/c^2) ∧
    ν * (∫ x, ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤
      profileSlopeCost * (P/c) * b⁻¹ := by
  have ha := mul_pos hl hr
  have hk : l*r*(1+K.rOut) ≤ 1/4 := by nlinarith
  have hν := (Real.rpow_pos_of_pos hb (-(1/2:ℝ))).le
  constructor
  · refine (mul_le_mul_of_nonneg_left
      (wave_laplacian_scale hl hr hk hξ hb hc hmin h₃ y) hν).trans_eq ?_
    rw [mul_left_comm, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hb).ne', mul_one]
  · refine (mul_le_mul_of_nonneg_left
      (wave_gradient_scale hl hr hr' hK hξ hb hc hmin h₃ y) hν).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hb, show -(1/2:ℝ) + -(1/2:ℝ) = -1 by norm_num,
      Real.rpow_neg_one]

private theorem older_mass {S : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hA : |A| * r ≤ S * √b) (y : Torus) :
    let u := A • profile l r K ξ y
    (∫ x, ‖u x‖ ∂boxVolume l) ≤
      4*π * velocityCost * (S * √b) * r^2 * (1 + Real.log (1/(l*r))) ∧
    (∫ x, ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤
      profileSlopeCost * (S * √b) * r := by
  have ha := mul_pos hl hr
  have hg := profileSlopeCost_pos
  have hu := velocityCost_pos
  constructor
  · refine (le_add_of_nonneg_right
      (integral_nonneg (μ := boxVolume l) (fun x => mul_nonneg
        (div_nonneg (flatDist_nonneg x y) hl.le) (norm_nonneg _)))).trans
      ((wave_mass_moment hl hr hr' hK hξ y A).trans ?_)
    have hm := profileLog_le ha (by linarith)
    have hn : 0 ≤ 1 + Real.log (1/(l*r)) := add_nonneg zero_le_one
      (Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith)))
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans
      (mul_le_mul_of_nonneg_right ?_ hn)
    rw [mul_assoc (4*π*velocityCost), show |A| * r^3 = |A| * r * r^2 by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (sq_nonneg _)) (by positivity)
  · refine (wave_gradient_mass hl hr hr' hK hξ y A).trans
      ((mul_le_of_le_one_right (by positivity) ?_).trans ?_)
    · exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
    rw [pow_two, ← mul_assoc |A|, mul_assoc profileSlopeCost (S * √b)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hr.le) hg.le

end CriticalNS.Pulse

end Shard_PulseScale

section Shard_PulseCross

/-!
Cross terms from Section 4. The product bound on scalar components is shared by both orderings.
Each tensor component requires only the matching partial derivative in its divergence, and energy requires only the three diagonal components.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real RealInnerProductSpace

variable {l r s b d A B P Q S L J T : ℝ} {K K' : Hill.Kernel}
  {ξ η : Vec} {x y : Torus} {u v : Slice}

@[expose] def EntryProducts (l : ℝ) (u v : Slice) (T : ℝ) : Prop :=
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
    (hs₀ : s ≤ b^(-ρ_s)) (hB : |B| * s ≤ S * √b)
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

private theorem mass_sum_le {f : ι → Torus → ℝ} (hf : ∀ j ∈ I, Continuous (f j)) (l : ℝ) :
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

private theorem EntryProducts.sum_right {w : ι → Slice} {p : ι → ℝ}
    (hu : SmoothSlice u) (hw : ∀ j ∈ I, SmoothSlice (w j))
    (h : ∀ j ∈ I, EntryProducts l u (w j) (p j)) :
    EntryProducts l u (∑ j ∈ I, w j) (∑ j ∈ I, p j) :=
  (EntryProducts.sum_left hw hu (fun j hj => (h j hj).symm)).symm

end CriticalNS.Pulse

end Shard_PulseCross

section Shard_PulseDefectScale

/-!
Amplitude-weighted profile error and self-energy from Section 4. Mollification width b⁻⁴ produces b⁻⁸,
and period ratio yields b^(-6+γ); only the error tensor retains a logarithm. Exponents needed in the manuscript are listed at the end.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real

variable {l r b γ c A C D L M : ℝ} {K : Hill.Kernel} {ξ : Vec}

private theorem profile_ratio_cube (hl : 0 < l) (hr : 0 < r) (hb : 0 < b)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) :
    (l*r)^3 ≤ (D*C)^3 * b^(-6+γ) := by
  have ha := mul_le_mul hl' hr' hr.le (hl.le.trans hl')
  refine (pow_le_pow_left₀ (mul_pos hl hr).le ha 3).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg_one b,
    show D * b^(-1:ℝ) * (C * b^(-1+γ/3)) =
      (D*C) * (b^(-1:ℝ)*b^(-1+γ/3)) by ring,
    ← Real.rpow_add hb, mul_pow, ← Real.rpow_mul_natCast hb.le]
  congr 2
  push_cast
  ring

theorem kernel_radius_le_one (hb : 1 ≤ b) (hK : K.rOut ≤ 1/b^4) : K.rOut ≤ 1 :=
  hK.trans (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hb) |>.trans_eq one_div_one)

private theorem smoothing_rate (hb : 0 < b) (hK : K.rOut ≤ 1/b^4) :
    K.rOut^2 ≤ b^(-(8:ℝ)) := by
  refine (pow_le_pow_left₀ K.rOut_pos.le hK 2).trans_eq ?_
  rw [Real.rpow_neg hb.le, one_div, inv_pow, ← pow_mul]
  norm_num

theorem profile_energy (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    |(∫ x, ‖(A • profile l r K ξ y) x‖^2 ∂boxVolume l) - CV*r^3*A^2| ≤
      A^2 * r^3 * (smoothingEnergyCost*K.rOut^2 + periodicEnergyCost greenCost * (l*r)^3) := by
  have ha := mul_pos hl hr
  have hg := green_comparison ha hr' hK hξ
  have he := hg.energyw_unit ha (by nlinarith) hξ
  rw [integral_boxVolume hl]
  simp only [profile, Pi.smul_apply]
  rw [translated_energy_eq, ← mul_assoc,
    show CV*r^3*A^2 = ((l^3)⁻¹ * A^2) * ((l*r)^3 * CV) by field_simp,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l^3)⁻¹ * A^2)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (l^3)⁻¹ * A^2)).trans_eq
    (by field_simp)

theorem profile_energy_rate (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b) (hs : l*r ≤ 1/100)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (y : Torus) :
    |(∫ x, ‖(A • profile l r K ξ y) x‖^2 ∂boxVolume l) - CV*r^3*A^2| ≤
      M * (smoothingEnergyCost * b^(-(8:ℝ)) +
        periodicEnergyCost greenCost * ((D*C)^3 * b^(-6+γ))) := by
  have hb' : 0 < b := by linarith
  have hM := (show 0 ≤ A^2 * r^3 by positivity).trans hA
  have hp := (green_comparison (mul_pos hl hr) hs (kernel_radius_le_one hb hK) hξ
    ).periodic_energy_nonneg (mul_pos hl hr)
  have hq := smoothingEnergyCost_nonneg
  refine (profile_energy hl hr hs (kernel_radius_le_one hb hK) hξ y A).trans ?_
  exact mul_le_mul hA (add_le_add (mul_le_mul_of_nonneg_left (smoothing_rate hb' hK) hq)
    (mul_le_mul_of_nonneg_left (profile_ratio_cube hl hr hb' hl' hr') hp))
    (by positivity) hM

theorem shifted_error_rate (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b) (hs : l*r ≤ 1/100)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (hL : 1 ≤ L)
    (hlog : profileLog (l*r) ≤ L) (y : Torus) :
    let Q := shiftedError l r K ξ y A
    tensorMass (boxVolume l) Q + r * physicalL1 l⁻¹ (physicalDiv l⁻¹ Q) ≤
      M * (defectSmoothingCost * b^(-(8:ℝ)) +
        defectPeriodicCost * ((D*C)^3 * b^(-6+γ)) * L) := by
  have hb' : 0 < b := by linarith
  have hM := (show 0 ≤ A^2 * r^3 by positivity).trans hA
  have hp := defectPeriodicCost_pos
  have hq := defectSmoothingCost_pos
  have hL' : 0 < L := by linarith
  refine (shifted_error hl hr hs (kernel_radius_le_one hb hK) hξ hL hlog y A).trans ?_
  exact mul_le_mul hA (add_le_add (mul_le_mul_of_nonneg_left (smoothing_rate hb' hK) hq.le)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (profile_ratio_cube hl hr hb' hl' hr') hp.le) hL'.le))
    (by positivity) hM

theorem defect_rate_le {σ X Y Z : ℝ} (hb : 1 ≤ b) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (hL : 0 ≤ L) (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ) :
    X * b^(-(8:ℝ)) + Y * (Z * b^(-6+γ)) * L ≤ (X + Y*Z*L) * b^(-σ) := by
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hσ)) hX) ?_
  rw [← mul_assoc Y, mul_right_comm (Y*Z)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith : -6+γ ≤ -σ)) (by positivity)

private theorem profile_ratio_nonneg (hl : 0 < l) (hr : 0 < r) (hb : 0 < b)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) : 0 ≤ (D*C)^3 := by
  have hD : 0 < D := (mul_pos hl hb).trans_le ((le_div_iff₀ hb).mp hl')
  have hC := nonneg_of_mul_nonneg_left (hr.le.trans hr') (Real.rpow_pos_of_pos hb _)
  positivity

private theorem profile_energy_scale {σ : ℝ} (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b) (hs : l*r ≤ 1/100)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ) (y : Torus) :
    |(∫ x, ‖(A • profile l r K ξ y) x‖^2 ∂boxVolume l) - CV*r^3*A^2| ≤
      M * (smoothingEnergyCost + periodicEnergyCost greenCost * (D*C)^3) * b^(-σ) := by
  have hM := (show 0 ≤ A^2 * r^3 by positivity).trans hA
  have hp := (green_comparison (mul_pos hl hr) hs (kernel_radius_le_one hb hK) hξ
    ).periodic_energy_nonneg (mul_pos hl hr)
  refine (profile_energy_rate hl hr hb hs hl' hr' hK hξ hA y).trans ?_
  rw [mul_assoc M]
  apply mul_le_mul_of_nonneg_left _ hM
  simpa only [mul_one] using defect_rate_le hb smoothingEnergyCost_nonneg hp
    (profile_ratio_nonneg hl hr (by linarith) hl' hr') zero_le_one hσ hγ

@[expose] def defectPrice (M D C L : ℝ) :=
  M * (defectSmoothingCost + defectPeriodicCost * (D*C)^3 * L)

private theorem shifted_error_scale {σ : ℝ} (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b)
    (hs : l*r ≤ 1/100) (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (hL : 1 ≤ L) (hlog : profileLog (l*r) ≤ L)
    (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ) (hc : 0 < c) (hmin : c ≤ b*r) (y : Torus) :
    let Q := shiftedError l r K ξ y A
    tensorMass (boxVolume l) Q ≤ defectPrice M D C L * b^(-σ) ∧
    physicalL1 l⁻¹ (physicalDiv l⁻¹ Q) ≤ defectPrice M D C L / c * b^(1-σ) := by
  have hb' : 0 < b := by linarith
  have hM := (show 0 ≤ A^2 * r^3 by positivity).trans hA
  have hi := defect_rate_le hb defectSmoothingCost_pos.le defectPeriodicCost_pos.le
    (profile_ratio_nonneg hl hr hb' hl' hr') (by linarith : 0 ≤ L) hσ hγ
  have hh := (shifted_error_rate hl hr hb hs hl' hr' hK hξ hA hL hlog y).trans
    (mul_le_mul_of_nonneg_left hi hM)
  rw [← mul_assoc M] at hh
  intro Q
  have hn : 0 ≤ physicalL1 l⁻¹ (physicalDiv l⁻¹ Q) := by
    rw [physicalL1_boxVolume (inv_pos.mpr hl)]
    exact integral_nonneg fun _ => norm_nonneg _
  refine ⟨(le_add_of_nonneg_right (mul_nonneg hr.le hn)).trans hh, ?_⟩
  have hd := (le_add_of_nonneg_left (tensorMass_nonneg _ _)).trans hh
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
  refine (mul_le_mul_of_nonneg_right hmin hn).trans ?_
  rw [mul_assoc b]
  refine (mul_le_mul_of_nonneg_left hd hb'.le).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hb', Real.rpow_one, mul_left_comm]
  rfl

private theorem shifted_error_fourth (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b)
    (hs : l*r ≤ 1/100) (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (hL : 1 ≤ L) (hlog : profileLog (l*r) ≤ L)
    (hγ : γ ≤ 2) (hc : 0 < c) (hmin : c ≤ b*r) (y : Torus) :
    let Q := shiftedError l r K ξ y A
    tensorMass (boxVolume l) Q ≤ defectPrice M D C L * b^(-(4:ℝ)) ∧
    physicalL1 l⁻¹ (physicalDiv l⁻¹ Q) ≤ defectPrice M D C L / c * b^(-(3:ℝ)) := by
  simpa only [show (1:ℝ)-4 = -3 by norm_num] using
    shifted_error_scale hl hr hb hs hl' hr' hK hξ hA hL hlog (by norm_num : (4:ℝ) ≤ 8)
      (by linarith) hc hmin y

end CriticalNS.Pulse

end Shard_PulseDefectScale

section Shard_PulseDrift

/-!
Subtract from the transport velocity the constant vector absorbed into center motion. Mean estimates are applied only to the remaining drift difference,
so the mass of the divergence is governed precisely by velocity mass and the center-gradient moment.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real RealInnerProductSpace

variable {l r b A P F G : ℝ} {K : Hill.Kernel} {ξ : Vec} {u w : Slice}

@[expose] def driftStress (y : Torus) (u w : Slice) :=
  outerTensor w (u - fun _ => u y) + outerTensor u w

theorem driftStress_split (y : Torus) (u w : Slice) :
    driftStress y u w + outerTensor w (fun _ => u y) = advectiveStress u w := by
  ext i j x
  simp only [driftStress, advectiveStress, outerTensor, Pi.add_apply, Pi.sub_apply, PiLp.sub_apply]
  ring

private theorem centered_smooth (hu : SmoothSlice u) (y : Torus) :
    SmoothSlice (u - fun _ => u y) :=
  fun i => ContDiff.sub (hu i) contDiff_const

private theorem centered_solenoidal (hu : SmoothSlice u) (hu₀ : divergenceX u = 0) (y : Torus) :
    divergenceX (u - fun _ => u y) = 0 := by
  have hc : SmoothSlice (fun _ => u y) := fun _ => contDiff_const
  rw [divergenceX_sub hu hc, hu₀]
  ext x
  simp [divergenceX, partialX]

theorem smooth_driftStress (hu : SmoothSlice u) (hw : SmoothSlice w) (y : Torus) :
    SmoothTensor (driftStress y u w) :=
  smoothTensor_add (smooth_outerTensor hw (centered_smooth hu y)) (smooth_outerTensor hu hw)

private theorem div_driftStress (hu : SmoothSlice u) (hw : SmoothSlice w)
    (hu₀ : divergenceX u = 0) (hw₀ : divergenceX w = 0) (D : ℝ) (y : Torus) :
    physicalDiv D (driftStress y u w) =
      physicalAdvection D (u - fun _ => u y) w + physicalAdvection D w u := by
  have hc := centered_smooth hu y
  rw [driftStress, physicalDiv_add (smooth_outerTensor hw hc) (smooth_outerTensor hu hw),
    physicalDiv_outer hw hc (centered_solenoidal hu hu₀ y), physicalDiv_outer hu hw hw₀]

private theorem norm_driftStress (hF : ∀ x, ‖u x‖ ≤ F) (w : Slice) (y x : Torus) :
    ‖tensorValue (driftStress y u w) x‖ ≤ 3 * F * ‖w x‖ := by
  have he : tensorValue (driftStress y u w) x =
      tensorValue (outerTensor w (u - fun _ => u y)) x + tensorValue (outerTensor u w) x := by
    ext i j
    rfl
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_outerTensor, norm_outerTensor, Pi.sub_apply]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (hF x) (hF y))) (norm_nonneg (w x)))
    (mul_le_mul_of_nonneg_right (hF x) (norm_nonneg (w x)))).trans_eq ?_
  ring

private theorem norm_div_driftStress (hu : SmoothSlice u) (hw : SmoothSlice w)
    (hu₀ : divergenceX u = 0) (hw₀ : divergenceX w = 0)
    (hl : 0 < l) (hG : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G) (y x : Torus) :
    ‖physicalDiv l⁻¹ (driftStress y u w) x‖ ≤
      G * (‖w x‖ + flatDist x y/l * ‖spatialGradient l⁻¹ w x‖) := by
  have hc := gradient_lipschitz (inv_pos.mpr hl) hu hG y x
  rw [flatDist_comm] at hc
  rw [div_driftStress hu hw hu₀ hw₀, Pi.add_apply]
  refine (norm_add_le _ _).trans ?_
  have had := norm_advection l⁻¹ (u - fun _ => u y) w x
  rw [Pi.sub_apply] at had
  have hwd := norm_advection l⁻¹ w u x
  refine (add_le_add (had.trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg (spatialGradient l⁻¹ w x)))) (hwd.trans
      (mul_le_mul_of_nonneg_left (hG x) (norm_nonneg (w x))))).trans_eq ?_
  ring

private theorem drift_mass (hw : SmoothSlice w) (hF : ∀ x, ‖u x‖ ≤ F) (l : ℝ) (y : Torus) :
    tensorMass (boxVolume l) (driftStress y u w) ≤
      3*F * (∫ x, ‖w x‖ ∂boxVolume l) := by
  have hi : Integrable (fun x => ‖w x‖) (boxVolume l) :=
    hw.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.const_mul _) (ae_of_all _ (norm_driftStress hF w y))

private theorem drift_div_mass (hu : SmoothSlice u) (hw : SmoothSlice w)
    (hu₀ : divergenceX u = 0) (hw₀ : divergenceX w = 0)
    (hl : 0 < l) (hG : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G) (y : Torus) :
    physicalL1 l⁻¹ (physicalDiv l⁻¹ (driftStress y u w)) ≤
      G * ((∫ x, ‖w x‖ ∂boxVolume l) +
        (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ w x‖ ∂boxVolume l)) := by
  have hi : Integrable (fun x => ‖w x‖) (boxVolume l) :=
    hw.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun x => flatDist x y/l * ‖spatialGradient l⁻¹ w x‖) (boxVolume l) :=
    (((continuous_flatDist y).div_const l).mul (continuous_spatialGradient l⁻¹ hw).norm
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [physicalL1_boxVolume (inv_pos.mpr hl), inv_inv, ← integral_add hi hj, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((hi.add hj).const_mul _) (ae_of_all _ (norm_div_driftStress hu hw hu₀ hw₀ hl hG y))

theorem wave_solenoidal (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (y : Torus) (A : ℝ) : divergenceX (A • profile l r K ξ y) = 0 := by
  have hd : divergenceX (profile l r K ξ y) = 0 := by
    unfold profile
    simp only [sub_eq_add_neg, divergenceX_translate, periodVelocity_div (mul_pos hl hr) hk]
    rfl
  rw [divergenceX_smul (smooth_profile hl hr hk ξ y), hd]
  ext x
  simp

@[expose] def waveMassCost (P L : ℝ) := 4*π * velocityCost * P * L

theorem wave_mass_bound {L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (h₃ : |A| * r^3 ≤ P * τ b)
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L) (y : Torus) :
    let v := A • profile l r K ξ y
    (∫ x, ‖v x‖ ∂boxVolume l) +
      (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ v x‖ ∂boxVolume l) ≤
      waveMassCost P L * τ b := by
  have hv := velocityCost_pos
  refine (wave_mass_moment hl hr hr' hK hξ y A).trans
    ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4*π*velocityCost))
    hL).trans_eq (by unfold waveMassCost; ring)

theorem wave_drift {L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hb : 0 < b) (h₃ : |A| * r^3 ≤ P * τ b)
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L)
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^driftVelExp)
    (hG : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G * b^driftGradExp) (y : Torus) :
    let v := A • profile l r K ξ y
    let T := driftStress y u v
    tensorMass (boxVolume l) T ≤ 3*F * waveMassCost P L * b^(-driftEnergyDecay) ∧
    physicalL1 l⁻¹ (physicalDiv l⁻¹ T) ≤ G * waveMassCost P L * b^(-driftForceDecay) ∧
    |∫ x, ⟪u x,v x⟫ ∂boxVolume l| ≤ F * waveMassCost P L * b^(-driftEnergyDecay) := by
  intro v T
  have ha := mul_pos hl hr
  have hk : l*r*K.rOut < 1/2 := by nlinarith
  have hv : SmoothSlice v := (smooth_profile hl hr hk ξ y).smul A
  have hv₀ : divergenceX v = 0 := wave_solenoidal hl hr hk ξ y A
  have hm := wave_mass_bound hl hr hr' hK hξ h₃ hL hlog y
  have hs : (∫ x, ‖v x‖ ∂boxVolume l) ≤ waveMassCost P L * τ b :=
    (le_add_of_nonneg_right (integral_nonneg (fun x =>
      mul_nonneg (div_nonneg (flatDist_nonneg x y) hl.le) (norm_nonneg _)))).trans hm
  have hF₀ := (norm_nonneg _).trans (hF 0)
  have hG₀ := (norm_nonneg _).trans (hG 0)
  obtain ⟨h₁,h₂,_⟩ := drift_exponents hb
  refine ⟨?_, ?_, ?_⟩
  · refine (drift_mass hv hF l y).trans
      ((mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) hF₀)).trans_eq ?_)
    rw [← h₁]
    ring
  · refine (drift_div_mass hu hv hu₀ hv₀ hl hG y).trans
      ((mul_le_mul_of_nonneg_left hm hG₀).trans_eq ?_)
    rw [← h₂]
    ring
  · have he := inner_le_top (inv_pos.mpr hl) hv hF
    rw [physicalL1_boxVolume (inv_pos.mpr hl), inv_inv] at he
    simp_rw [real_inner_comm (v _) (u _)]
    refine he.trans ((mul_le_mul_of_nonneg_right hs hF₀).trans_eq ?_)
    rw [← h₁]
    ring

end CriticalNS.Pulse

end Shard_PulseDrift

section Shard_PulsePairing

/-!
Energy pairing between a zero-mean divergence-free field and a pulse. Moving the projection onto the test field restricts control to values on the input ball,
eliminating logarithms from long velocity tails. Kernel radii, amplitudes, and directions of new and prior pulses may all differ.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale
open scoped Real RealInnerProductSpace

variable {l r s b d A B F : ℝ} {K K' : Hill.Kernel} {ξ η : Vec} {u : Slice} {x y : Torus}

@[expose] def inputProfile (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (x t : Torus) :=
  periodInput (l*r) K ξ (t-x)

theorem inputProfile_smooth (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (x : Torus) : SmoothSlice (inputProfile l r K ξ x) := by
  intro i
  simpa only [inputProfile, sub_eq_add_neg] using
    smooth_translate (smooth_periodInput (mul_pos hl hr) hk ξ i) (-x)

theorem inputProfile_zero (hl : 0 < l) (hr : 0 < r) (K : Hill.Kernel)
    (ξ : Vec) (x t : Torus) (ht : l*r*(1+K.rOut) ≤ flatDist t x) :
    inputProfile l r K ξ x t = 0 :=
  periodInput_zero (mul_pos hl hr) K ξ (by rwa [centered_dist])

theorem inputProfile_leray (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (x : Torus) :
    leray (inputProfile l r K ξ x) = profile l r K ξ x := by
  unfold inputProfile profile periodVelocity
  simpa only [sub_eq_add_neg] using
    leray_translate (smooth_periodInput (mul_pos hl hr) hk ξ) (-x)

private theorem wave_mean (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (x : Torus) (A : ℝ) :
    (∫ t, (A • profile l r K ξ x) t ∂dx) = 0 := by
  rw [← inputProfile_leray hl hr hk, ← leray_smul (inputProfile_smooth hl hr hk ξ x)]
  exact integral_leray ((inputProfile_smooth hl hr hk ξ x).smul A)

theorem inputProfile_mass (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (x : Torus) (A : ℝ) :
    (∫ t, ‖(A • inputProfile l r K ξ x) t‖ ∂boxVolume l) = 2*π * (|A| * r^3) := by
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, inputProfile]
  rw [integral_const_mul, integral_box_center hl (fun z => ‖periodInput (l*r) K ξ z‖),
    integral_boxVolume hl, integral_norm_periodInput (mul_pos hl hr) hk hξ]
  field_simp

private theorem inputProfile_pair (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hu : SmoothSlice u) (hum : (∫ t, u t ∂dx) = 0) (hud : divergenceX u = 0)
    (ξ : Vec) (x : Torus) (A : ℝ) :
    (∫ t, ⟪u t, (A • profile l r K ξ x) t⟫ ∂boxVolume l) =
    (∫ t, ⟪u t, (A • inputProfile l r K ξ x) t⟫ ∂boxVolume l) := by
  have hs := inputProfile_smooth hl hr hk ξ x
  rw [integral_boxVolume hl, integral_boxVolume hl, ← inputProfile_leray hl hr hk,
    ← leray_smul hs, ← integral_inner_leray_self_adjoint hu (hs.smul A),
    leray_eq_self hum hud]

theorem local_pair_bound (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (hu : SmoothSlice u) (hum : (∫ t, u t ∂dx) = 0) (hud : divergenceX u = 0)
    (hF : ∀ t, flatDist t x < l*r*(1+K.rOut) → ‖u t‖ ≤ F) (A : ℝ) :
    |∫ t, ⟪u t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤ 2*π * (|A| * r^3) * F := by
  have hk' : l*r*K.rOut < 1/2 := by linarith [mul_pos hl hr]
  have hi : Integrable (fun t => ‖(A • inputProfile l r K ξ x) t‖) (boxVolume l) :=
    ((inputProfile_smooth hl hr hk' ξ x).smul A).continuous.norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [inputProfile_pair hl hr hk' hu hum hud, ← inputProfile_mass hl hr hk hξ x A,
    ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mul_const F) (ae_of_all _ fun t => ?_)
  rcases lt_or_ge (flatDist t x) (l*r*(1+K.rOut)) with ht | ht
  · rw [mul_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hF t ht) (norm_nonneg _))
  simp [inputProfile_zero hl hr K ξ x t ht]

private theorem separated_energy_gap (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (hs : 0 < s) (hs' : l*s ≤ 1/100)
    (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hd : 0 ≤ d) (hsep : l*d + l*r*(1+K.rOut) ≤ flatDist x y) (A B : ℝ) :
    |∫ t, ⟪(B • profile l s K' η y) t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      2*π * (|A| * r^3) * (valueTailCost greenCost * (|B| * s^3) / (s+d)^3) := by
  have hk' : l*s*K'.rOut < 1/2 := by nlinarith [mul_pos hl hs]
  refine local_pair_bound hl hr hk hξ ((smooth_profile hl hs hk' η y).smul B)
    (wave_mean hl hs hk' η y B) (wave_solenoidal hl hs hk' η y B) ?_ A
  intro t ht
  have hty : d ≤ flatDist t y / l := by
    rw [le_div_iff₀ hl]
    have h := flatDist_triangle x t y
    rw [flatDist_comm x t] at h
    linarith
  have hc := value_cost_pos
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (profile_tail hl hs hs' hK' hη y t) (abs_nonneg B)).trans ?_
  rw [← mul_div_assoc, mul_left_comm |B|]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hty) 3)

@[expose] def crossValueCost : ℝ := 2 * π * (2^3 * valueTailCost greenCost)

theorem crossValueCost_pos : 0 < crossValueCost := by
  have h := value_cost_pos
  unfold crossValueCost
  positivity

private theorem separated_energy (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (hs : 0 < s) (hs' : l*s ≤ 1/100)
    (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hd : 0 < d) (hcore : r*(1+K.rOut) ≤ d/2)
    (hsep : l*d ≤ flatDist x y) (A B : ℝ) :
    |∫ t, ⟪(B • profile l s K' η y) t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      crossValueCost * (|A| * r^3) * (|B| * s^3 / d^3) := by
  have hxy : l*(d/2) + l*r*(1+K.rOut) ≤ flatDist x y := by
    linarith [mul_le_mul_of_nonneg_left hcore hl.le]
  have hc := value_cost_pos
  refine (separated_energy_gap hl hr hk hξ hs hs' hK' hη
    (by positivity : 0 ≤ d/2) hxy A B).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ valueTailCost greenCost * (|B| * s^3))
    (by positivity : 0 < (d/2)^3)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hs.le) 3))
    (by positivity : 0 ≤ 2*π*(|A| * r^3))).trans_eq ?_
  unfold crossValueCost
  ring

variable {P Q : ℝ}

theorem new_pair_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hcore : r*(1+K.rOut) ≤ separation b/2)
    (hsep : l * separation b ≤ flatDist x y)
    (hA : |A| * r^3 ≤ P * τ b) (hB : |B| * s^3 ≤ Q * τ b) :
    |∫ t, ⟪(B • profile l s K' η y) t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      crossValueCost * P * Q * b^(-pairValueDecay) := by
  have hd := separation_pos hb
  have hP := nonneg_of_mul_nonneg_left ((show 0 ≤ |A| * r^3 by positivity).trans hA) (τ_pos hb)
  have hc := crossValueCost_pos
  have ht := τ_pos hb
  refine (separated_energy hl hr hk hξ hs hs' hK' hη hd hcore hsep A B).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hA hc.le)
    (div_le_div_of_nonneg_right hB (pow_pos hd _).le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pair_value_exponent hb]
  ring

private theorem prior_pair_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hcore : r*(1+K.rOut) ≤ separation b/2)
    (hsep : l * separation b ≤ flatDist x y)
    (hA : |A| * r^3 ≤ P * τ b) (hs₀ : s ≤ b^(-ρ_s)) (hB : |B| * s ≤ Q * √b) :
    |∫ t, ⟪(B • profile l s K' η y) t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      crossValueCost * P * Q * b^(-smallPriorVelDecay) := by
  have hd := separation_pos hb
  have hP := nonneg_of_mul_nonneg_left ((show 0 ≤ |A| * r^3 by positivity).trans hA) (τ_pos hb)
  have hc := crossValueCost_pos
  have ht := τ_pos hb
  refine (separated_energy hl hr hk hξ hs hs' hK' hη hd hcore hsep A B).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hA hc.le)
    (div_le_div_of_nonneg_right (prior_moments hb hs hs₀ hB).1 (pow_pos hd _).le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_div_assoc Q, (prior_core_near hb).1, ← (prior_new_exponents hb).1]
  ring

private theorem broad_pair_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (hu : SmoothSlice u) (hum : (∫ t, u t ∂dx) = 0) (hud : divergenceX u = 0)
    (hF : ∀ t, ‖u t‖ ≤ F * b^driftVelExp) (hA : |A| * r^3 ≤ P * τ b) (x : Torus) :
    |∫ t, ⟪u t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      2*π * P * F * b^(-driftEnergyDecay) := by
  have hF₀ := (norm_nonneg _).trans (hF 0)
  refine (local_pair_bound hl hr hk hξ hu hum hud (fun t _ => hF t) A).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA
    (by positivity : 0 ≤ 2*π)) hF₀).trans_eq ?_
  rw [← (drift_exponents hb).1]
  ring

private theorem correction_pair_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (hu : SmoothSlice u) (hum : (∫ t, u t ∂dx) = 0) (hud : divergenceX u = 0)
    (hF : ∀ t, ‖u t‖ ≤ F) (hA : |A| * r^3 ≤ P * τ b) (x : Torus) :
    |∫ t, ⟪u t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      2*π * P * F * b^(-(3/2:ℝ)) := by
  have hF₀ := (norm_nonneg _).trans (hF 0)
  refine (local_pair_bound hl hr hk hξ hu hum hud (fun t _ => hF t) A).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA
    (by positivity : 0 ≤ 2*π)) hF₀).trans_eq ?_
  rw [τ_rpow hb]
  ring

end CriticalNS.Pulse

end Shard_PulsePairing

section Shard_PulseSlope

/-!
Time derivative of a single pulse at a given instant. Here A' acts only on the amplitude, while translation speed also includes the broad drift at the center;
l is the reciprocal physical period.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale

@[expose] def inputSlope (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (p : Torus)
    (A A' : ℝ) (V : Slice) :=
  A' • inputProfile l r K ξ p - l • along (A • ξ + V p) (A • inputProfile l r K ξ p)

variable {l r : ℝ} {K : Hill.Kernel}

theorem smooth_inputSlope (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (p : Torus) (A A' : ℝ) (V : Slice) :
    SmoothSlice (inputSlope l r K ξ p A A' V) := by
  have hi := inputProfile_smooth hl hr hk ξ p
  exact (hi.smul A').sub ((smooth_along (hi.smul A) _).smul l)

private theorem leray_inputSlope (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (p : Torus) (A A' : ℝ) (V : Slice) :
    leray (inputSlope l r K ξ p A A' V) =
      A' • profile l r K ξ p - l • along (A • ξ + V p) (A • profile l r K ξ p) := by
  have hi := inputProfile_smooth hl hr hk ξ p
  rw [inputSlope, leray_sub (hi.smul A') ((smooth_along (hi.smul A) _).smul l),
    leray_smul hi, leray_smul (smooth_along (hi.smul A) _), leray_along (hi.smul A),
    leray_smul hi, inputProfile_leray hl hr hk]

end CriticalNS.Pulse

end Shard_PulseSlope

section Shard_PulseEquation

/-!
Instantaneous equation of a single pulse. The constant vector in the translation speed is isolated inside the transport tensor.
The periodic travel formula cancels the self-directional derivative, leaving the input amplitude derivative and the divergence of the profile error.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Damped CriticalNS.Scheme

variable {l r A A' : ℝ} {K : Hill.Kernel} {ξ : Vec} {M : TensorField} {u : Slice}

@[expose] def movedTensor (p : Torus) (M : TensorField) : TensorField := fun i j x => M i j (x-p)

private theorem smooth_movedTensor (hM : SmoothTensor M) (p : Torus) :
    SmoothTensor (movedTensor p M) := by
  intro i j
  unfold movedTensor
  simpa only [sub_eq_add_neg] using smooth_translate (hM i j) (-p)

private theorem tensorDiv_moved (M : TensorField) (p : Torus) :
    tensorDiv (movedTensor p M) = fun x => tensorDiv M (x-p) := by
  ext x i
  rw [tensorDiv_apply, tensorDiv_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold movedTensor
  simp only [sub_eq_add_neg]
  exact congrFun (partialX_translate (M i j) (-p) j) x

private theorem projected_moved (hM : SmoothTensor M) (l A : ℝ) (p : Torus) :
    leray (physicalDiv l⁻¹ (A • movedTensor p M)) =
      l • A • fun x => leray (tensorDiv M) (x-p) := by
  have hs := smoothTensor_smul (smooth_movedTensor hM p) A
  rw [physicalDiv, inv_inv, leray_smul hs.div, tensorDiv_smul (smooth_movedTensor hM p),
    leray_smul (smooth_movedTensor hM p).div, tensorDiv_moved]
  simp only [sub_eq_add_neg]
  rw [leray_translate hM.div]

private theorem outer_profile (l r A : ℝ) (K : Hill.Kernel) (ξ : Vec) (p : Torus) :
    outerTensor (A • profile l r K ξ p) (A • profile l r K ξ p) =
      A^2 • movedTensor p (squareTensor (periodVelocity (l*r) K ξ)) := by
  ext i j x
  simp only [profile, squareTensor, movedTensor, outerTensor, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private theorem along_profile (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (p : Torus) (A : ℝ) :
    along (A • ξ) (A • profile l r K ξ p) =
      A^2 • fun x => along ξ (periodVelocity (l*r) K ξ) (x-p) := by
  have hs := smooth_profile hl hr hk ξ p
  ext x i
  rw [along_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, along_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : partialX j (fun z => profile l r K ξ p z i) x =
      partialX j (fun z => periodVelocity (l*r) K ξ z i) (x-p) :=
    congrArg (fun f : Slice => f x i) (partialSlice_center _ _ j)
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, partialX_const_mul (hs i), he]
  ring

private theorem profile_travel (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hξ : ‖ξ‖ = 1) (p : Torus) (A : ℝ) :
    let w := A • profile l r K ξ p
    leray (physicalDiv l⁻¹ (outerTensor w w)) =
      l • along (A • ξ) w + leray (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) := by
  have ha := mul_pos hl hr
  have h := sub_eq_iff_eq_add'.mp (periodic_travel_error ha hk hξ)
  dsimp only
  rw [outer_profile, projected_moved (smooth_squareTensor (smooth_periodVelocity ha hk ξ)),
    along_profile hl hr hk, show shiftedError l r K ξ p A =
      A^2 • movedTensor p (periodError (l*r) K ξ) by rfl,
    projected_moved (smooth_periodError ha hk hξ), h]
  funext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_add]

@[expose] def pulseTransport (u : Slice) (c : Vec) :=
  outerTensor u u + outerTensor u (fun _ => c)

theorem smooth_pulseTransport (hu : SmoothSlice u) (c : Vec) :
    SmoothTensor (pulseTransport u c) :=
  smoothTensor_add (smooth_outerTensor hu hu) (smooth_outerTensor hu (fun _ => contDiff_const))

private theorem pulse_transport_div (hu : SmoothSlice u) (l : ℝ) (c : Vec) :
    physicalDiv l⁻¹ (pulseTransport u c) = physicalDiv l⁻¹ (outerTensor u u) + l • along c u := by
  have hc : SmoothSlice (fun _ => c) := fun _ => contDiff_const
  have he : outerTensor u (fun _ => c) = directionalTensor u c := by
    ext i j x
    exact mul_comm _ _
  rw [pulseTransport, physicalDiv_add (smooth_outerTensor hu hu) (smooth_outerTensor hu hc), he,
    physicalDiv, physicalDiv, tensorDiv_directionalTensor hu, inv_inv]

private theorem along_add_direction (a c : Vec) (u : Slice) :
    along (a+c) u = along a u + along c u := by
  simp only [along, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

theorem pulse_equation (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hξ : ‖ξ‖ = 1) (p : Torus) (A A' : ℝ) (V : Slice) :
    let w := A • profile l r K ξ p
    leray (inputSlope l r K ξ p A A' V) +
      leray (physicalDiv l⁻¹ (pulseTransport w (V p))) =
    leray (A' • inputProfile l r K ξ p) +
      leray (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) := by
  intro w
  have hw : SmoothSlice w := (smooth_profile hl hr hk ξ p).smul A
  have hw₀ : leray w = w :=
    leray_eq_self (wave_mean hl hr hk ξ p A) (wave_solenoidal hl hr hk ξ p A)
  have hd : SmoothSlice (physicalDiv l⁻¹ (outerTensor w w)) :=
    (smooth_outerTensor hw hw).div.smul _
  have hi := inputProfile_smooth hl hr hk ξ p
  rw [pulse_transport_div hw, leray_add hd ((smooth_along hw _).smul l),
    leray_smul (smooth_along hw _), leray_along hw, hw₀,
    leray_inputSlope hl hr hk, leray_smul hi, inputProfile_leray hl hr hk,
    along_add_direction, smul_add]
  dsimp only [w]
  rw [profile_travel hl hr hk hξ p A]
  abel

theorem pulse_equation_pair (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hξ : ‖ξ‖ = 1) (p : Torus) (A A' : ℝ) (V : Slice) (φ : SpatialTest) :
    let w := A • profile l r K ξ p
    boxPair l⁻¹ φ (leray (inputSlope l r K ξ p A A' V)) +
      boxPair l⁻¹ φ (physicalDiv l⁻¹ (pulseTransport w (V p))) =
    boxPair l⁻¹ φ (A' • inputProfile l r K ξ p) +
      boxPair l⁻¹ φ (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) := by
  intro w
  have hw : SmoothSlice w := (smooth_profile hl hr hk ξ p).smul A
  have hZ := smooth_inputSlope hl hr hk ξ p A A' V
  have hT : SmoothSlice (physicalDiv l⁻¹ (pulseTransport w (V p))) :=
    (smooth_pulseTransport hw _).div.smul _
  have hQ : SmoothSlice (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) :=
    (smooth_shiftedError hl hr hk hξ p A).div.smul _
  have hI := (inputProfile_smooth hl hr hk ξ p).smul A'
  have he := congrArg (boxPair l⁻¹ φ) (pulse_equation hl hr hk hξ p A A' V)
  rw [boxPair_add _ _ (smooth_leray hZ) (smooth_leray hT),
    boxPair_add _ _ (smooth_leray hI) (smooth_leray hQ), boxPair_leray (inv_pos.mpr hl) _ hT,
    boxPair_leray (inv_pos.mpr hl) _ hI, boxPair_leray (inv_pos.mpr hl) _ hQ] at he
  exact he

end CriticalNS.Pulse

end Shard_PulseEquation

section Shard_PulseTranslate

/-! Realized time derivative of a pulse with drift. Translate an arbitrary smooth profile on the torus first,
then substitute the Euclidean center equation. The length factor l of translated coordinates appears only once. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Chart CriticalNS.Fourier Rotations Hill
variable {l r a b t d : ℝ} {u : Slice} {X : ℝ → Vec} {A : ℝ → ℝ}
    {K : Hill.Kernel} {V : Velocity} {ξ : Vec}

@[expose] def shifted (u : Slice) (p : Torus) : Slice := fun x => u (x-p)

private theorem shifted_smooth (hu : SmoothSlice u) (p : Torus) : SmoothSlice (shifted u p) := by
  intro i
  simpa only [shifted,sub_eq_add_neg] using smooth_translate (hu i) (-p)

private theorem shifted_partial (u : Slice) (p : Torus) (j : Axis) :
    partialSlice j (shifted u p) = shifted (partialSlice j u) p := by
  ext x i
  simpa only [partialSlice_apply,shifted,sub_eq_add_neg] using
    congrFun (partialX_translate (fun y => u y i) (-p) j) x

theorem shifted_partials (u : Slice) (p : Torus) (L : List Axis) :
    partialsSlice L (shifted u p) = shifted (partialsSlice L u) p := by
  induction L with
  | nil => rfl
  | cons j L ih => rw [partialsSlice_cons,ih,shifted_partial,partialsSlice_cons]

private theorem shifted_along (u : Slice) (p : Torus) (v : Vec) :
    along v (shifted u p) = shifted (along v u) p := by
  funext x
  simp only [along,Finset.sum_apply,Pi.smul_apply,shifted_partial]
  rfl

theorem along_smul_input (hu : SmoothSlice u) (A : ℝ) (v : Vec) :
    along v (A • u) = A • along v u := by
  simp only [along,partialSlice_smul hu, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

private theorem fderiv_along (hu : SmoothSlice u) (x v : Vec) :
    fderiv ℝ (u ∘ wrap) x v = along v u (wrap x) := by
  have h := congrArg (fderiv ℝ (u ∘ wrap) x) (axis_decomposition v)
  rw [← h]
  simp only [map_sum,map_smul,fderiv_wrap_axis hu,along,Finset.sum_apply,Pi.smul_apply]

private theorem shifted_hasDerivAt (hu : SmoothSlice u) {v : Vec} (hX : HasDerivAt X v t)
    (l : ℝ) (x : Torus) :
    HasDerivAt (fun s => shifted u (scaledWrap l (X s)) x)
      (-(l • along v (shifted u (scaledWrap l (X t))) x)) t := by
  have hf : ContDiff ℝ ∞ (u ∘ wrap) :=
    ContDiff.comp (g := fun y => u (project y)) hu.contDiff PiLp.contDiff_ofLp
  have ht : HasDerivAt (fun s => rep x - l • X s) (-(l • v)) t := by
    simpa using ((hX.const_smul l).hasFDerivAt.const_sub (rep x)).hasDerivAt
  have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht
  rw [map_neg,map_smul,fderiv_along hu] at h
  simp only [Function.comp_def,wrap_sub,wrap_rep] at h
  rw [shifted_along]
  exact h

private theorem scaled_shift_hasDerivAt (hu : SmoothSlice u) {v : Vec} (hX : HasDerivAt X v t)
    (hA : HasDerivAt A d t) (l : ℝ) (x : Torus) :
    HasDerivAt (fun s => A s • shifted u (scaledWrap l (X s)) x)
      (d • shifted u (scaledWrap l (X t)) x -
       l • along v (A t • shifted u (scaledWrap l (X t))) x) t := by
  refine (hA.smul (shifted_hasDerivAt hu hX l x)).congr_deriv ?_
  rw [along_smul_input (shifted_smooth hu _),Pi.smul_apply,smul_neg,smul_comm (A t)]
  abel

@[expose] def movingInput (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (A : ℝ → ℝ) (X : ℝ → Vec)
    (s : ℝ) : Slice := A s • inputProfile l r K ξ (scaledWrap l (X s))

theorem movingInput_derivative (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hX : CenterMotion l (Icc a b) V A ξ X) (ht : t ∈ Ioo a b) (hA : HasDerivAt A d t)
    (x : Torus) :
    HasDerivAt (fun s => movingInput l r K ξ A X s x)
      (inputSlope l r K ξ (scaledWrap l (X t)) (A t) d (V t) x) t :=
  scaled_shift_hasDerivAt (smooth_periodInput (mul_pos hl hr) hk ξ) (hX.interior ht) hA l x


end CriticalNS.Pulse

end Shard_PulseTranslate

section Shard_PulseExtension

/-! Zero extension outside windows and local overlap. Global moduli are controlled by the instantaneous overlap of closed windows,
without summing active sets at both endpoints. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open scoped NNReal

theorem pulse_extension {F : Type*} [NormedAddCommGroup F]
    {u : ℝ → F} {a b : ℝ} {C : ℝ≥0} (hab : a ≤ b)
    (h : LipschitzOnWith C u (Icc a b))
    (hzero : ∀ t, t ≤ a ∨ b ≤ t → u t = 0) : LipschitzWith C u := by
  have he (t : ℝ) : u (projIcc a b hab t) = u t := by
    rcases le_or_gt t a with ht|ht
    · rw [projIcc_of_le_left hab ht]
      exact (hzero a (.inl le_rfl)).trans (hzero t (.inl ht)).symm
    rcases le_or_gt b t with ht'|ht'
    · rw [projIcc_of_right_le hab ht']
      exact (hzero b (.inr le_rfl)).trans (hzero t (.inr ht')).symm
    rw [projIcc_of_mem hab ⟨ht.le,ht'.le⟩]
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [← he s, ← he t]
  refine (h.dist_le_mul _ (projIcc a b hab s).property _ (projIcc a b hab t).property).trans ?_
  exact mul_le_mul_of_nonneg_left (by simpa using! (LipschitzWith.projIcc hab).dist_le_mul s t)
    C.coe_nonneg

private theorem window_lip_global {F : Type*} [MetricSpace F] {u : ℝ → F} {C : ℝ≥0}
    (hc : Continuous u)
    (h : ∀ t : ℝ, ∀ᶠ s in 𝓝 t, dist (u s) (u t) ≤ (C:ℝ) * dist s t) :
    LipschitzWith C u := by
  have ho (a b : ℝ) (hab : a ≤ b) : dist (u b) (u a) ≤ C * dist b a := by
    let S := {x | dist (u x) (u a) ≤ C * dist x a}
    have hs : IsClosed S := isClosed_le (hc.dist continuous_const)
      (continuous_const.mul (continuous_id.dist continuous_const))
    refine (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      (show a ∈ S by simp [S]) ?_ (right_mem_Icc.mpr hab)
    rintro t ⟨ht,ht',_⟩
    change dist (u t) (u a) ≤ C * dist t a at ht
    filter_upwards [(h t).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hst
    change t < s at hst
    refine (dist_triangle _ (u t) _).trans ((add_le_add hs ht).trans_eq ?_)
    rw [← mul_add,Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hst),
      abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg (sub_nonneg.mpr (ht'.trans hst.le))]
    ring
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rcases le_total t s with hts|hst
  · exact ho t s hts
  rw [dist_comm,dist_comm s]
  exact ho s t hst

private theorem overlap_modulus {F ι : Type*} [NormedAddCommGroup F]
    (I : Finset ι) (u : ι → ℝ → F) (J : ℝ → Finset ι) (C : ι → ℝ≥0) (M : ℝ≥0)
    (h : ∀ i ∈ I, LipschitzWith (C i) (u i))
    (hC : ∀ s, ∑ i ∈ J s, C i ≤ M)
    (hzero : ∀ i ∈ I, ∀ t, i ∉ J t → ∀ᶠ s in 𝓝 t, u i s = 0) :
    ∀ t : ℝ, ∀ᶠ s in 𝓝 t,
      dist (∑ i ∈ I, u i s) (∑ i ∈ I, u i t) ≤ (M:ℝ) * dist s t := by
  intro t
  classical
  have h_ev : ∀ᶠ s in 𝓝 t, ∀ i ∈ I, i ∉ J t → u i s = 0 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases hiJ : i ∈ J t
    · exact Eventually.of_forall fun _ hnot => (hnot hiJ).elim
    · exact (hzero i hi t hiJ).mono fun _ hs _ => hs
  have ht : ∀ i ∈ I, i ∉ J t → u i t = 0 := h_ev.self_of_nhds
  refine h_ev.mono fun s hs => ?_
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  have h_eq : ∑ i ∈ I, (u i s - u i t) = ∑ i ∈ I ∩ J t, (u i s - u i t) := by
    refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
    intro i hi hnot
    have hiJ : i ∉ J t := fun hJ => hnot (Finset.mem_inter.mpr ⟨hi, hJ⟩)
    rw [hs i hi hiJ, ht i hi hiJ, sub_self]
  rw [h_eq]
  calc
    ‖∑ i ∈ I ∩ J t, (u i s - u i t)‖
      ≤ ∑ i ∈ I ∩ J t, ‖u i s - u i t‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I ∩ J t, (C i : ℝ) * dist s t := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← dist_eq_norm]
      exact (h i (Finset.mem_of_mem_inter_left hi)).dist_le_mul s t
    _ ≤ ∑ i ∈ J t, (C i : ℝ) * dist s t := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
      intro i _ _
      positivity
    _ = (∑ i ∈ J t, (C i : ℝ)) * dist s t := (Finset.sum_mul _ _ _).symm
    _ ≤ (M : ℝ) * dist s t := by
      gcongr
      exact_mod_cast hC t


private theorem window_sum_lipschitz {F ι : Type*} [NormedAddCommGroup F]
    (I : Finset ι) (u : ι → ℝ → F) (J : ℝ → Finset ι) (C : ι → ℝ≥0) (M : ℝ≥0)
    (h : ∀ i ∈ I, LipschitzWith (C i) (u i))
    (hC : ∀ s, ∑ i ∈ J s, C i ≤ M)
    (hzero : ∀ i ∈ I, ∀ t, i ∉ J t → ∀ᶠ s in 𝓝 t, u i s = 0) :
    LipschitzWith M (fun s => ∑ i ∈ I, u i s) :=
  window_lip_global (continuous_finsetSum I (fun i hi => (h i hi).continuous))
    (overlap_modulus I u J C M h hC hzero)


end CriticalNS.Pulse

end Shard_PulseExtension
