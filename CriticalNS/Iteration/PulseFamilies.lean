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

open MeasureTheory CriticalNS.Fourier Set Filter
open scoped Real RealInnerProductSpace Topology

namespace CriticalNS.Pulse

/-!
## Pulse Entries

Scalar components of realized pulses. Coordinate errors are retained up to the component bounds needed for interactions,
without inflating to the full Frobenius norm of the gradient.
-/

open Chart Hill Scale

variable {a l r b d A H : ℝ} {K : Hill.Kernel} {ξ : Vec}

@[expose] def entryValueCost := 6 * 3^3 + greenCost 0
@[expose] def entryFirstCost := 22 * 3^4 + greenCost 1

private theorem entryValueCost_pos : 0 < entryValueCost := by unfold entryValueCost; positivity
private theorem entryFirstCost_pos : 0 < entryFirstCost := by unfold entryFirstCost; positivity

private theorem entry_tail_of_central {u v C : ℝ} {k m : ℕ} (hl : 0 < l) (hr : 0 < r)
    (hr' : l * r ≤ 1 / 100) (hK : K.rOut ≤ 1) (hC : 0 ≤ C) (x y : Torus)
    (hdiff : |u - v| ≤ greenCost m * (l * r)^3)
    (hv : |v| ≤ C * (2 + K.rOut)^k * Chart.tail (l * r) k (flatDist (x - y) 0)) :
    |A| * ((l^k / l^3) * |u|) ≤
      |A| * ((C * 3^k + greenCost m) * r^3 / (r + flatDist x y / l)^k) := by
  have ha := mul_pos hl hr
  have hk := K.rOut_pos
  have ht := tail_nonneg ha k (flatDist_nonneg (x - y) 0)
  have hfl := cube_tail_floor ha (small_cube_scale hr') (x - y) k
  calc |A| * ((l^k / l^3) * |u|)
      ≤ |A| * ((l^k / l^3) * (C * (2 + K.rOut)^k * Chart.tail (l * r) k (flatDist (x - y) 0) +
          greenCost m * (l * r)^3)) := by gcongr; linarith [abs_sub_abs_le_abs_sub u v]
    _ ≤ |A| * ((l^k / l^3) * (C * 3^k * Chart.tail (l * r) k (flatDist (x - y) 0) +
          greenCost m * Chart.tail (l * r) k (flatDist (x - y) 0))) := by gcongr; linarith
    _ = |A| * ((C * 3^k + greenCost m) * ((l^k / l^3) * Chart.tail (l * r) k (flatDist x y))) := by
        rw [centered_dist]; ring
    _ = _ := by rw [← tail_scale hl r (flatDist x y) k, Chart.tail, ← mul_div_assoc]

def entry (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y : Torus) (A : ℝ) (i : Axis) (x : Torus) :=
  A * profile l r K ξ y x i

@[expose] def entryMassCost := 4 * π * entryValueCost
@[expose] def entrySlopeCost := 4 * π/3 * entryFirstCost
@[expose] def farValueCost := 2^3 * entryValueCost
@[expose] def farFirstCost := 2^4 * entryFirstCost

theorem entryMassCost_pos : 0 < entryMassCost := mul_pos (by positivity) entryValueCost_pos
theorem entrySlopeCost_pos : 0 < entrySlopeCost := mul_pos (by positivity) entryFirstCost_pos
theorem farValueCost_pos : 0 < farValueCost := mul_pos (by positivity) entryValueCost_pos
theorem farFirstCost_pos : 0 < farFirstCost := mul_pos (by positivity) entryFirstCost_pos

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
  have hk : l * r * K.rOut < 1 / 2 := by nlinarith
  have hf : SmoothScalar (entry l r K ξ y A i) := (smooth_profile hl hr hk ξ y).smul A i
  have htail (x : Torus) :
      |entry l r K ξ y A i x| ≤ |A| * (entryValueCost * r^3 / (r + flatDist x y / l)^3) := by
    have h := entry_tail_of_central (A := A) (k := 3) (m := 0) (C := 6) hl hr hr' hK
      (by norm_num) x y ((green_comparison ha hr' hK hξ).component_diff i (x - y)) <| by
      rw [central, scaled, component_average, ← rep_norm]
      exact (coord_le _ _).trans (scaled_value_bound ha hξ K _)
    simpa only [entry, profile, entryValueCost, abs_mul, div_self (pow_pos hl _).ne', one_mul] using h
  have hdtail (x : Torus) : |spatialD l j (entry l r K ξ y A i) x| ≤
      |A| * (entryFirstCost * r^3 / (r + flatDist x y / l)^4) := by
    have h := (green_comparison ha hr' hK hξ).first i j (rep_mem (x - y))
    have hi := (component_continuous ξ i).locallyIntegrable (μ := volume)
    rw [wrap_rep, scaled_deriv ((average_smooth K hi).differentiable (by simp)),
      smul_eq_mul, average_weak_partial K hi (g := partialV ξ j i) (j := j)
        (fun _ => V_weak_partial hξ i j), Real.norm_eq_abs] at h
    have hbd := entry_tail_of_central (A := A) (k := 4) (m := 1) (C := 22) hl hr hr' hK
      (by norm_num) x y h <| by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ha), ← Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (average_decay_one_add (by norm_num : (0 : ℝ) ≤ 22)
        (partial_integrable hξ j i).locallyIntegrable (fun z => by
          rw [partialV, Real.norm_eq_abs]; exact (coord_le _ _).trans (dV_decay hξ _ (axis_norm j)))
        K _) (inv_pos.mpr ha).le).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (l * r)⁻¹), Chart.tail, rep_norm]
      field_simp
    have he : partialX j (fun z => profile l r K ξ y z i) x =
        partialX j (fun z => periodVelocity (l * r) K ξ z i) (x - y) :=
      congrArg (fun f : Slice => f x i) (partialSlice_center _ _ j)
    rw [show l^4 / l^3 = l by field_simp] at hbd
    rw [entryFirstCost]; convert hbd using 1
    change |l * partialX j (fun t => A * profile l r K ξ y t i) x| = _
    simp only [partialX_const_mul (smooth_profile hl hr hk ξ y i), he, mul_left_comm,
      abs_mul, abs_of_pos hl]
  have hv := entryValueCost_pos; have hf₁ := entryFirstCost_pos
  refine ⟨hf, farBound_of_decay hd hr (abs_nonneg _) hv.le h₃ htail,
    farBound_of_decay hd hr (abs_nonneg _) hf₁.le h₃ hdtail, ?_, ?_⟩
  · have hm := entryMassCost_pos
    calc mass (boxVolume l) (entry l r K ξ y A i)
        ≤ entryMassCost * profileLog (l * r) * (|A| * r^3) :=
          (scaled_mass hl hr (abs_nonneg A) hv.le hf.continuous htail).trans_eq
            (by unfold entryMassCost profileLog; ring)
      _ ≤ entryMassCost * L * H₃ := by gcongr
  · have hs := entrySlopeCost_pos
    have h1 : (1 / (l * r + 1))^3 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    calc mass (boxVolume l) (spatialD l j (entry l r K ξ y A i))
        ≤ entrySlopeCost * (|A| * r^2) * (1 / (l * r + 1))^3 :=
          (scaled_gradient hl hr (abs_nonneg A) hf₁.le (spatialD_continuous hf l j) hdtail).trans_eq
            (by unfold entrySlopeCost; ring)
      _ ≤ entrySlopeCost * (|A| * r^2) * 1 := by gcongr
      _ ≤ entrySlopeCost * H₂ := by rw [mul_one]; gcongr

end CriticalNS.Pulse

namespace CriticalNS.Fourier

/-!
## Residual Sum

Dual triangle inequality on finite sums of error distributions, without requiring each distribution to have finite norm.
-/

open UnitAddTorus Rotations Chart
open scoped FourierTransform ContDiff ComplexConjugate

open scoped ENNReal
variable {ι V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : V →ₗ[ℝ] E} {G H : V →ₗ[ℝ] ℝ}

theorem dualSize_sum_bound {S : Finset ι} {F : ι → V →ₗ[ℝ] ℝ} {K : ι → ℝ} {A : ℝ}
    (hn : ∀ i ∈ S, 0 ≤ K i) (h : ∀ i ∈ S, dualSize J (F i) ≤ ENNReal.ofReal (K i))
    (hs : ∑ i ∈ S, K i ≤ A) : dualSize J (∑ i ∈ S, F i) ≤ ENNReal.ofReal A := by
  refine iSup_le fun v => iSup_le fun hv => ?_
  calc ENNReal.ofReal |(∑ i ∈ S, F i) v|
      ≤ ENNReal.ofReal (∑ i ∈ S, |F i v|) := by
        rw [LinearMap.sum_apply]; exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ S, ENNReal.ofReal |F i v| := ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
    _ ≤ ∑ i ∈ S, ENNReal.ofReal (K i) := Finset.sum_le_sum fun i hi =>
        (le_iSup_of_le v (le_iSup_of_le hv le_rfl) : ENNReal.ofReal |F i v| ≤ dualSize J (F i)).trans
          (h i hi)
    _ = ENNReal.ofReal (∑ i ∈ S, K i) := (ENNReal.ofReal_sum_of_nonneg hn).symm
    _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal hs

end CriticalNS.Fourier

namespace CriticalNS.Pulse

open Chart Hill Scale Damped

/-!
## Pulse Pairs

Interaction of separated pulses from Section 4. Here P and Q control amplitude times radius cubed and squared, respectively,
and L appears only where velocity mass is needed. Both pulses may have distinct radii and mollifying kernels.
-/

section

variable {l r s b d A B P Q S L J : ℝ} {K K' : Hill.Kernel} {ξ η : Vec} {x y : Torus}

/-! A radius lower bound c/b together with the third moment yields the second moment. -/
theorem new_second_moment {c : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : c ≤ b*r)
    (h₃ : |A| * r^3 ≤ P * τ b) :
    |A| * r^2 ≤ (P/c) * b^(-(1/2:ℝ)) := by
  have ht : b * τ b = b^(-(1/2:ℝ)) := by
    rw [τ_rpow hb]; nth_rw 1 [← Real.rpow_one b]; rw [← Real.rpow_add hb]; norm_num
  rw [← ht, div_mul_eq_mul_div, le_div_iff₀ hc]
  calc |A| * r^2 * c ≤ |A| * r^2 * (b * r) := by gcongr
    _ = b * (|A| * r^3) := by ring
    _ ≤ b * (P * τ b) := by gcongr
    _ = P * (b * τ b) := by ring

@[expose] def newPairScale (b d P Q L : ℝ) :=
  pairScale b d (2*(farValueCost*P)*(entryMassCost*L*P))
    (2*(farFirstCost*P)*(entryMassCost*L*P)) (2*(farValueCost*P)*(entrySlopeCost*Q))

section
variable [CriticalNS.Scale.Exponents]

theorem newPairScale_le (hb : 1 ≤ b) (hP : 0 ≤ P) (hL : 0 ≤ L) (Q : ℝ) :
    newPairScale b (separation b) P Q L ≤
      (2*(farValueCost*P)*(entryMassCost*L*P) +
        2*(farFirstCost*P)*(entryMassCost*L*P) +
        2*(farValueCost*P)*(entrySlopeCost*Q)) * b^(-pairDecay) := by
  have := farValueCost_pos; have := farFirstCost_pos; have := entryMassCost_pos
  exact pairScale_le hb (by positivity) (by positivity)

/-- Scale conversion of the prior pulse is already absorbed into the amplitude B and radius s. -/
theorem prior_moments (hb : 0 < b) (hs : 0 < s) (hs₀ : s ≤ b^(-ρ_s))
    (hB : |B| * s ≤ S * √b) :
    |B| * s^3 ≤ S * (√b * b^(-(2 * ρ_s))) ∧
    |B| * s^2 ≤ S * b^smallSlopeExp := by
  have hS : 0 ≤ S := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ |B| * s).trans hB) (by positivity)
  constructor
  · calc |B| * s^3 = (|B| * s) * s^2 := by ring
      _ ≤ (S * √b) * (b^(-ρ_s))^2 := by gcongr
      _ = S * (√b * b^(-(2 * ρ_s))) := by
        rw [← Real.rpow_mul_natCast hb.le, mul_assoc]; congr 3; push_cast; ring
  · calc |B| * s^2 = (|B| * s) * s := by ring
      _ ≤ (S * √b) * b^(-ρ_s) := by gcongr
      _ = S * b^smallSlopeExp := by
        rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hb, smallSlopeExp]; ring_nf

@[expose] def priorPairScale (b S J P Q L : ℝ) := priorScale b
  (farValueCost*S) (farFirstCost*S) (farValueCost*P) (farFirstCost*P)
  (entryMassCost*J*S) (entrySlopeCost*S) (entryMassCost*L*P) (entrySlopeCost*Q)

theorem priorPairScale_le (hb : 1 ≤ b) (hS : 0 ≤ S) (hJ : 0 ≤ J)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (Q : ℝ) :
    priorPairScale b S J P Q L ≤
      (farValueCost*S*(entryMassCost*L*P) + farValueCost*P*(entryMassCost*J*S) +
        ((farFirstCost*S*(entryMassCost*L*P) + farValueCost*P*(entrySlopeCost*S)) +
        (farValueCost*S*(entrySlopeCost*Q) + farFirstCost*P*(entryMassCost*J*S)))) *
        b^(-smallPriorDecay) := by
  have := farValueCost_pos; have := farFirstCost_pos
  have := entryMassCost_pos; have := entrySlopeCost_pos
  exact priorScale_le hb (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)

end

end

/-!
## Pulse Stress

Estimate each tensor component together with the unique directional derivative appearing in its divergence before summing over components,
avoiding norm losses on the full third-order tensor.
-/

section

variable {l r a A B : ℝ} {K : Hill.Kernel} {ξ : Vec} {M : TensorField}

private theorem stress_entries (hl : 0 < l) (ha : 0 ≤ a) (hM : SmoothTensor M)
    (h : ∀ i j, mass (boxVolume l) (M i j) +
      a * mass (boxVolume l) (spatialD l j (M i j)) ≤ B) :
    tensorMass (boxVolume l) M + a * physicalL1 l⁻¹ (physicalDiv l⁻¹ M) ≤ 9 * B := by
  have hsum {E : Type} [NormedAddCommGroup E] {F : Torus → E} {g : Axis → Axis → Torus → ℝ}
      (hg : ∀ i j, Continuous (g i j)) (hpt : ∀ x, ‖F x‖ ≤ ∑ i, ∑ j, |g i j x|) :
      (∫ x, ‖F x‖ ∂boxVolume l) ≤ ∑ i, ∑ j, mass (boxVolume l) (g i j) := by
    have hi (i j : Axis) := integrable_abs (boxVolume l) (hg i j)
    have hj (i : Axis) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
    simp only [mass, ← integral_finsetSum _ (fun j _ => hi _ j),
      ← integral_finsetSum _ (fun i _ => hj i)]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_finsetSum _ fun i _ => hj i) (ae_of_all _ hpt)
  calc _ ≤ (∑ i, ∑ j, mass (boxVolume l) (M i j)) +
          a * ∑ i, ∑ j, mass (boxVolume l) (spatialD l j (M i j)) := by
        gcongr
        · exact hsum (fun i j => (hM i j).continuous) fun x => by
            have h := norm_tensorValue_entries M x; rw [Finset.sum_comm] at h
            simpa only [Real.norm_eq_abs] using h
        · rw [physicalL1_boxVolume (inv_pos.mpr hl), inv_inv]
          refine hsum (fun i j => spatialD_continuous (hM i j) l j) fun x =>
            (norm_three_le_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [physicalDiv_apply, inv_inv, Real.norm_eq_abs]
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, (mass (boxVolume l) (M i j) +
          a * mass (boxVolume l) (spatialD l j (M i j))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ _i : Axis, ∑ _j : Axis, B := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = 9 * B := by simp [Axis]; ring

@[expose] def shiftedError (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y : Torus) (A : ℝ) : TensorField :=
  fun i j x => A^2 * periodError (l*r) K ξ i j (x-y)

theorem smooth_shiftedError (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2) (hξ : ‖ξ‖ = 1)
    (y : Torus) (A : ℝ) : SmoothTensor (shiftedError l r K ξ y A) := fun i j => by
  have h : SmoothScalar (fun x => periodError (l*r) K ξ i j (x - y)) := by
    simpa only [sub_eq_add_neg] using
      smooth_translate (smooth_periodError (mul_pos hl hr) hk hξ i j) (-y)
  exact contDiff_const.mul h

@[expose] def defectSmoothingCost := 9 * (covarianceValueCost + covarianceFirstCost)
@[expose] def defectPeriodicCost := 9 * (periodValueCost greenCost + periodFirstCost greenCost)

theorem defectSmoothingCost_pos : 0 < defectSmoothingCost := by
  have := covarianceValueCost_nonneg; have := covarianceFirstCost_pos
  unfold defectSmoothingCost; positivity

theorem defectPeriodicCost_pos : 0 < defectPeriodicCost := by
  unfold defectPeriodicCost periodValueCost periodFirstCost; positivity

/-!
## Pulse Scale

Single-pulse scalings from Section 4. Derive amplitude, velocity, derivative, and viscous prices termwise from a single third-moment bound and radius lower bound.
Only velocity mass and first moment incur logarithms.
-/

variable {l r b c A P : ℝ} {K : Hill.Kernel} {ξ : Vec}

theorem wave_gradient_scale (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hb : 0 < b) (hc : 0 < c)
    (hmin : c ≤ b*r) (h₃ : |A| * r^3 ≤ P * τ b) (y : Torus) :
    (∫ x, ‖spatialGradient l⁻¹ (A • profile l r K ξ y) x‖ ∂boxVolume l) ≤
      profileSlopeCost * (P/c) * b^(-(1/2:ℝ)) := by
  have h₂ := new_second_moment hb hc hmin h₃
  have h1 : (1 / (l * r + 1))^3 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith [mul_pos hl hr]))
  calc _ ≤ profileSlopeCost * (|A| * r^2) * (1 / (l * r + 1))^3 :=
        wave_gradient_mass hl hr hr' hK hξ y A
    _ ≤ profileSlopeCost * (|A| * r^2) * 1 := by gcongr
    _ ≤ profileSlopeCost * (P / c * b^(-(1/2:ℝ))) := by rw [mul_one]; gcongr
    _ = _ := by ring

theorem wave_laplacian_scale (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) ≤ 1/4)
    (hξ : ‖ξ‖ = 1) (hb : 0 < b) (hc : 0 < c)
    (hmin : c ≤ b*r) (h₃ : |A| * r^3 ≤ P * τ b) (y : Torus) :
    (∫ x, ‖physicalLaplace l⁻¹ (A • profile l r K ξ y) x‖ ∂boxVolume l) ≤
      3 * hessianConstant * (P/c^2) * √b := by
  have hfm : |A| * r ≤ P / c^2 * √b := by
    have hτ : b^2 * τ b = √b := by
      rw [τ_rpow hb, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hb]; norm_num
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc |A| * r * c^2 ≤ |A| * r * (b * r)^2 := by gcongr
      _ = b^2 * (|A| * r^3) := by ring
      _ ≤ b^2 * (P * τ b) := by gcongr
      _ = P * √b := by rw [← hτ]; ring
  have := hessianConstant_pos
  calc _ ≤ 3 * hessianConstant * (|A| * r) := wave_laplacian_mass hl hr hk hξ y A
    _ ≤ 3 * hessianConstant * (P / c^2 * √b) := by gcongr
    _ = _ := by ring

end

/-!
## Pulse Cross

Cross terms from Section 4. The product bound on scalar components is shared by both orderings.
Each tensor component requires only the matching partial derivative in its divergence, and energy requires only the three diagonal components.
-/

section

variable {l r s b d A B P Q S L J T : ℝ} {K K' : Hill.Kernel}
  {ξ η : Vec} {x y : Torus} {u v : Slice}

@[expose] def EntryProducts (l : ℝ) (u v : Slice) (T : ℝ) : Prop :=
  ∀ i k j, mass (boxVolume l) (outerTensor u v i k) +
    mass (boxVolume l) (spatialD l j (outerTensor u v i k)) ≤ T

theorem EntryProducts.symm (h : EntryProducts l u v T) :
    EntryProducts l v u T := fun i k j => by
  rw [show outerTensor v u i k = outerTensor u v k i by funext x; exact mul_comm _ _]
  exact h k i j

theorem EntryProducts.outer (h : EntryProducts l u v T) (hl : 0 < l)
    (hu : SmoothSlice u) (hv : SmoothSlice v) :
    tensorMass (boxVolume l) (outerTensor u v) +
      physicalL1 l⁻¹ (physicalDiv l⁻¹ (outerTensor u v)) ≤ 9*T := by
  simpa only [one_mul] using stress_entries hl zero_le_one (smooth_outerTensor hu hv)
    fun i j => by simpa only [one_mul] using h i j j

theorem EntryProducts.advective (h : EntryProducts l u v T) (hl : 0 < l)
    (hu : SmoothSlice u) (hv : SmoothSlice v) :
    tensorMass (boxVolume l) (advectiveStress u v) +
      physicalL1 l⁻¹ (physicalDiv l⁻¹ (advectiveStress u v)) ≤ 18*T := by
  rw [← one_mul (physicalL1 l⁻¹ _)]
  refine (stress_entries hl zero_le_one (smooth_advectiveStress hu hv) (B := T + T) fun i j => ?_).trans_eq
    (by ring)
  have hf := smooth_outerTensor hu hv i j; have hg := smooth_outerTensor hv hu i j
  have hd : spatialD l j (advectiveStress u v i j) =
      spatialD l j (outerTensor u v i j) + spatialD l j (outerTensor v u i j) := by
    funext x; simp [advectiveStress, spatialD, partialX_add hf hg j, mul_add]
  rw [one_mul, hd]
  change mass (boxVolume l) (outerTensor u v i j + outerTensor v u i j) + _ ≤ _
  linarith [mass_add_le hf.continuous hg.continuous (boxVolume l),
    mass_add_le (spatialD_continuous hf l j) (spatialD_continuous hg l j) (boxVolume l),
    h i j j, h.symm i j j]

theorem EntryProducts.energy (h : EntryProducts l u v T)
    (hu : SmoothSlice u) (hv : SmoothSlice v) :
    |∫ x, ⟪u x, v x⟫ ∂boxVolume l| ≤ 3*T := by
  have hi (i : Axis) : Integrable (fun x => u x i * v x i) (boxVolume l) :=
    (smooth_outerTensor hu hv i i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [Hill.inner_sum, integral_finsetSum _ (fun i _ => hi i)]
  calc _ ≤ ∑ i : Axis, |∫ x, u x i * v x i ∂boxVolume l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Axis, T := Finset.sum_le_sum fun i _ => abs_integral_le_integral_abs.trans
        ((le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)).trans (h i i i))
    _ = 3 * T := by simp [Axis]

theorem new_products (hl : 0 < l) (hb : 0 < b) (hd : 0 < d) (hsep : l*d ≤ flatDist x y)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hB₃ : |B| * s^3 ≤ P * τ b) (hB₂ : |B| * s^2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (hc : profileLog (l*s) ≤ L) :
    EntryProducts l (A • profile l r K ξ x) (B • profile l s K' η y) (newPairScale b d P Q L) := by
  intro i k j
  have hP := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ |A| * r^3).trans hA₃) (by positivity)
  obtain ⟨hf, hf₀, hf₁, hfM, hfN⟩ := entry_bounds hl hr hr' hK hξ hd hA₃ hA₂ hL ha x j i
  obtain ⟨hg, hg₀, hg₁, hgM, hgN⟩ := entry_bounds hl hs hs' hK' hη hd hB₃ hB₂ hL hc y j k
  rw [← mul_assoc] at hf₀ hf₁ hfM hfN hg₀ hg₁ hgM hgN
  have := farValueCost_pos; have := farFirstCost_pos
  exact pair_integral hf hg hl hb hd (by positivity) (by positivity)
    hsep hf₀ hg₀ hf₁ hg₁ hfM hgM hfN hgN

section
variable [CriticalNS.Scale.Exponents]

theorem prior_products (hl : 0 < l) (hb : 0 < b) (hsep : l * separation b ≤ flatDist x y)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hs₀ : s ≤ b^(-ρ_s)) (hB : |B| * s ≤ S * √b)
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (hJ : 0 ≤ J) (hc : profileLog (l*s) ≤ J) :
    EntryProducts l (B • profile l s K' η y) (A • profile l r K ξ x) (priorPairScale b S J P Q L) := by
  intro k i j
  have hP := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ |A| * r^3).trans hA₃) (by positivity)
  have hS := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ |B| * s).trans hB) (by positivity)
  obtain ⟨hw, hw₀, hw₁, hwM, hwN⟩ :=
    entry_bounds hl hr hr' hK hξ (separation_pos hb) hA₃ hA₂ hL ha x j i
  obtain ⟨h₃, h₂⟩ := prior_moments hb hs hs₀ hB
  obtain ⟨hu, hf, hg, huM, huN⟩ :=
    entry_bounds hl hs hs' hK' hη (separation_pos hb) h₃ h₂ hJ hc y j k
  rw [← mul_assoc, mul_div_assoc] at hw₀ hw₁ hf hg
  rw [(prior_core_near hb).1] at hf; rw [(prior_core_near hb).2] at hg
  rw [show √b * b^(-(2 * ρ_s)) = b^(-smallMassDecay) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb, smallMassDecay]; ring_nf] at huM
  rw [← mul_assoc] at hwM hwN huM huN
  have := farValueCost_pos; have := farFirstCost_pos
  exact prior_integral hu hw hb (by positivity) (by positivity) (by positivity) (by positivity)
    (near_of_separated hl hsep hf) (near_of_separated hl hsep hg) hw₀ hw₁ huM huN hwM hwN

end

theorem correction_products (hl : 0 < l) (hb : 1 ≤ b)
    (hr : 0 < r) (hr' : l*r ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hA₃ : |A| * r^3 ≤ P * τ b) (hA₂ : |A| * r^2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (ha : profileLog (l*r) ≤ L) (x : Torus)
    (hu : SmoothSlice u) (hu₀ : ∀ t, ‖u t‖ ≤ 1)
    (hu₁ : ∀ t, ‖spatialGradient l⁻¹ u t‖ ≤ 1) :
    EntryProducts l (A • profile l r K ξ x) u
      ((2 * (entryMassCost*L*P) + entrySlopeCost*Q) * b^(-(1/2:ℝ))) := by
  intro i k j
  have hb' : 0 < b := by linarith
  have hP := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ |A| * r^3).trans hA₃) (by positivity)
  have := entryMassCost_pos
  obtain ⟨hw, _, _, hwM, hwN⟩ := entry_bounds hl hr hr' hK hξ zero_lt_one hA₃ hA₂ hL ha x j i
  rw [← mul_assoc] at hwM hwN
  refine correction_integral (hu k) hw hb (by positivity)
    (fun t => (coord_le _ _).trans (hu₀ t)) (fun t => ?_) hwM hwN
  have he := (coord_le (spatialGradient l⁻¹ u t j) k).trans
    ((PiLp.norm_apply_le (spatialGradient l⁻¹ u t) j).trans (hu₁ t))
  rwa [spatialGradient_apply, inv_inv] at he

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
  have hd : spatialD l j (fun x => ∑ n ∈ I, f n x) = fun x => ∑ n ∈ I, spatialD l j (f n) x := by
    funext x; simp only [spatialD, partialX_sum I hf, Finset.mul_sum]
  rw [he, hd]
  calc _ ≤ (∑ n ∈ I, mass (boxVolume l) (f n)) + ∑ n ∈ I, mass (boxVolume l) (spatialD l j (f n)) :=
        add_le_add (mass_sum_le (fun n hn => (hf n hn).continuous) l)
          (mass_sum_le (fun n hn => spatialD_continuous (hf n hn) l j) l)
    _ = ∑ n ∈ I, (mass (boxVolume l) (f n) + mass (boxVolume l) (spatialD l j (f n))) :=
        Finset.sum_add_distrib.symm
    _ ≤ ∑ n ∈ I, p n := Finset.sum_le_sum fun n hn => h n hn i k j

end

/-!
## Pulse Defect Scale

Amplitude-weighted profile error and self-energy from Section 4. Mollification width b⁻⁴ produces b⁻⁸,
and period ratio yields b^(-6+γ); only the error tensor retains a logarithm. Exponents needed in the manuscript are listed at the end.
-/

section

variable {l r b γ c A C D L M : ℝ} {K : Hill.Kernel} {ξ : Vec}

theorem kernel_radius_le_one (hb : 1 ≤ b) (hK : K.rOut ≤ 1/b^4) : K.rOut ≤ 1 :=
  hK.trans (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hb) |>.trans_eq one_div_one)

private theorem defect_scale_step {c₁ c₂ : ℝ} (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hA : A^2 * r^3 ≤ M) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    A^2 * r^3 * (c₁ * K.rOut^2 + c₂ * (l*r)^3) ≤
      M * (c₁ * b^(-(8:ℝ)) + c₂ * ((D*C)^3 * b^(-6+γ))) := by
  have hb' : 0 < b := by linarith
  have hM : 0 ≤ M := (by positivity : 0 ≤ A^2 * r^3).trans hA
  have hD : 0 ≤ D / b := hl.le.trans hl'
  have hK2 : K.rOut^2 ≤ b^(-(8:ℝ)) := by
    have := K.rOut_pos
    calc K.rOut^2 ≤ (1 / b^4)^2 := by gcongr
      _ = b^(-(8:ℝ)) := by rw [Real.rpow_neg hb'.le, one_div, inv_pow, ← pow_mul]; norm_num
  have hlr3 : (l * r)^3 ≤ (D * C)^3 * b^(-6 + γ) := by
    calc (l * r)^3 ≤ (D / b * (C * b^(-1 + γ/3)))^3 := by gcongr
      _ = (D * C)^3 * (b^(-1:ℝ) * b^(-1 + γ/3))^3 := by rw [Real.rpow_neg_one]; ring
      _ = (D * C)^3 * b^(-6 + γ) := by
        rw [← Real.rpow_add hb', ← Real.rpow_mul_natCast hb'.le]; congr 2; push_cast; ring
  gcongr

theorem profile_energy (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    |(∫ x, ‖(A • profile l r K ξ y) x‖^2 ∂boxVolume l) - CV*r^3*A^2| ≤
      A^2 * r^3 * (smoothingEnergyCost*K.rOut^2 + periodicEnergyCost greenCost * (l*r)^3) := by
  have ha := mul_pos hl hr
  have he := (green_comparison ha hr' hK hξ).energyw_unit ha (by nlinarith) hξ
  simp only [integral_boxVolume hl, profile, Pi.smul_apply]
  rw [translated_energy_eq, ← mul_assoc,
    show CV*r^3*A^2 = ((l^3)⁻¹ * A^2) * ((l*r)^3 * CV) by field_simp,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l^3)⁻¹ * A^2)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp)

theorem profile_energy_rate (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b) (hs : l*r ≤ 1/100)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (y : Torus) :
    |(∫ x, ‖(A • profile l r K ξ y) x‖^2 ∂boxVolume l) - CV*r^3*A^2| ≤
      M * (smoothingEnergyCost * b^(-(8:ℝ)) +
        periodicEnergyCost greenCost * ((D*C)^3 * b^(-6+γ))) := by
  have hK1 := kernel_radius_le_one hb hK
  exact (profile_energy hl hr hs hK1 hξ y A).trans <|
    defect_scale_step hl hr hb hl' hr' hK hA smoothingEnergyCost_nonneg
      ((green_comparison (mul_pos hl hr) hs hK1 hξ).periodic_energy_nonneg (mul_pos hl hr))

theorem shifted_error_rate (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b) (hs : l*r ≤ 1/100)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (hL : 1 ≤ L)
    (hlog : profileLog (l*r) ≤ L) (y : Torus) :
    let Q := shiftedError l r K ξ y A
    tensorMass (boxVolume l) Q + r * physicalL1 l⁻¹ (physicalDiv l⁻¹ Q) ≤
      M * (defectSmoothingCost * b^(-(8:ℝ)) +
        defectPeriodicCost * ((D*C)^3 * b^(-6+γ)) * L) := by
  have ha := mul_pos hl hr; have hK1 := kernel_radius_le_one hb hK
  have hk : l * r * K.rOut < 1 / 2 := by nlinarith
  have hg := green_comparison ha hs hK1 hξ
  set c₁ := covarianceValueCost + covarianceFirstCost
  set c₂ := (periodValueCost greenCost + periodFirstCost greenCost) * L
  have hcm (f : Torus → ℝ) : mass (boxVolume l) (fun x => A^2 * f (x - y)) =
      (l^3)⁻¹ * (A^2 * ∫ x, |f x| ∂dx) := by
    rw [mass, integral_boxVolume hl]
    simp_rw [abs_mul, abs_of_nonneg (sq_nonneg A), integral_const_mul,
      integral_sub_right_eq_self (fun x => |f x|)]
  have hcomp (i j : Axis) : mass (boxVolume l) (shiftedError l r K ξ y A i j) +
      r * mass (boxVolume l) (spatialD l j (shiftedError l r K ξ y A i j)) ≤
      A^2 * r^3 * (c₁ * K.rOut^2 + c₂ * (l*r)^3) := by
    have hsp := smooth_periodError ha hk hξ i j
    have he : spatialD l j (shiftedError l r K ξ y A i j) =
        fun x => A^2 * (l * partialX j (periodError (l*r) K ξ i j) (x - y)) := by
      funext x
      change l * partialX j (fun t => A^2 * periodError (l*r) K ξ i j (t - y)) x = _
      simp only [sub_eq_add_neg, partialX_const_mul (smooth_translate hsp (-y)), partialX_translate]
      ring
    calc _ = (l^3)⁻¹ * (A^2 * ((∫ x, |periodError (l*r) K ξ i j x| ∂dx) +
            ∫ x, |l * r * partialX j (periodError (l*r) K ξ i j) x| ∂dx)) := by
          change mass (boxVolume l) (fun x => A^2 * periodError (l*r) K ξ i j (x - y)) + _ = _
          rw [he, hcm, hcm (fun x => l * partialX j (periodError (l*r) K ξ i j) x)]
          simp_rw [abs_mul, abs_of_pos hl, abs_of_pos hr, integral_const_mul]; ring
      _ ≤ (l^3)⁻¹ * (A^2 * ((l*r)^3 * (covarianceValueCost * K.rOut^2 +
            periodValueCost greenCost * (l*r)^3 * L) +
          (l*r)^3 * (covarianceFirstCost * K.rOut^2 +
            periodFirstCost greenCost * (l*r)^3 * L))) := by
          gcongr
          · exact (hg.error_value ha hk hK1 hξ i j).trans (hg.value_scale_le ha hK1 hL hlog)
          · exact (hg.error_first ha hk hK1 hξ i j j).trans (hg.first_scale_le ha hs hK1 hL hlog)
      _ = _ := by field_simp; ring
  have h1 : 0 ≤ c₁ := by
    have := covarianceValueCost_nonneg; have := covarianceFirstCost_pos; positivity
  have h2 : 0 ≤ c₂ := by unfold c₂ periodValueCost periodFirstCost; positivity
  have hds := defect_scale_step hl hr hb hl' hr' hK hA h1 h2
  calc _ ≤ 9 * (A^2 * r^3 * (c₁ * K.rOut^2 + c₂ * (l*r)^3)) :=
        stress_entries hl hr.le (smooth_shiftedError hl hr hk hξ y A) hcomp
    _ ≤ 9 * (M * (c₁ * b^(-(8:ℝ)) + c₂ * ((D*C)^3 * b^(-6+γ)))) := by gcongr
    _ = _ := by unfold c₁ c₂ defectSmoothingCost defectPeriodicCost; ring

theorem defect_rate_le {σ X Y Z : ℝ} (hb : 1 ≤ b) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (hL : 0 ≤ L) (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ) :
    X * b^(-(8:ℝ)) + Y * (Z * b^(-6+γ)) * L ≤ (X + Y*Z*L) * b^(-σ) := by
  calc X * b^(-(8:ℝ)) + Y * (Z * b^(-6+γ)) * L
      ≤ X * b^(-σ) + Y * (Z * b^(-σ)) * L := by gcongr; linarith
    _ = (X + Y*Z*L) * b^(-σ) := by ring

@[expose] def defectPrice (M D C L : ℝ) :=
  M * (defectSmoothingCost + defectPeriodicCost * (D*C)^3 * L)

end

/-!
## Pulse Drift

Subtract from the transport velocity the constant vector absorbed into center motion. Mean estimates are applied only to the remaining drift difference,
so the mass of the divergence is governed precisely by velocity mass and the center-gradient moment.
-/

section

variable {l r b A P F G : ℝ} {K : Hill.Kernel} {ξ : Vec} {u w : Slice}

@[expose] def driftStress (y : Torus) (u w : Slice) :=
  outerTensor w (u - fun _ => u y) + outerTensor u w

theorem driftStress_split (y : Torus) (u w : Slice) :
    driftStress y u w + outerTensor w (fun _ => u y) = advectiveStress u w := by
  ext i j x
  simp only [driftStress, advectiveStress, outerTensor, Pi.add_apply, Pi.sub_apply, PiLp.sub_apply]
  ring

theorem smooth_driftStress (hu : SmoothSlice u) (hw : SmoothSlice w) (y : Torus) :
    SmoothTensor (driftStress y u w) :=
  smoothTensor_add (smooth_outerTensor hw fun i => (hu i).sub contDiff_const)
    (smooth_outerTensor hu hw)

theorem wave_solenoidal (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (y : Torus) (A : ℝ) : divergenceX (A • profile l r K ξ y) = 0 := by
  have hd : divergenceX (profile l r K ξ y) = 0 := by
    unfold profile
    simp only [sub_eq_add_neg, divergenceX_translate, periodVelocity_div (mul_pos hl hr) hk]; rfl
  rw [divergenceX_smul (smooth_profile hl hr hk ξ y), hd]; ext x; simp

@[expose] def waveMassCost (P L : ℝ) := 4*π * velocityCost * P * L

theorem wave_mass_bound {L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (h₃ : |A| * r^3 ≤ P * τ b)
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L) (y : Torus) :
    let v := A • profile l r K ξ y
    (∫ x, ‖v x‖ ∂boxVolume l) +
      (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ v x‖ ∂boxVolume l) ≤
      waveMassCost P L * τ b := by
  calc _ ≤ 4 * π * velocityCost * (|A| * r^3) * profileLog (l*r) :=
        wave_mass_moment hl hr hr' hK hξ y A
    _ ≤ 4 * π * velocityCost * (|A| * r^3) * L := by gcongr
    _ ≤ 4 * π * velocityCost * (P * τ b) * L := by gcongr
    _ = waveMassCost P L * τ b := by unfold waveMassCost; ring

variable [CriticalNS.Scale.Exponents]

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
  set Fb := F * b^driftVelExp; set Gb := G * b^driftGradExp
  have ha := mul_pos hl hr; have hk : l * r * K.rOut < 1 / 2 := by nlinarith
  have hv : SmoothSlice v := (smooth_profile hl hr hk ξ y).smul A
  have hv₀ : divergenceX v = 0 := wave_solenoidal hl hr hk ξ y A
  have hm := wave_mass_bound hl hr hr' hK hξ h₃ hL hlog y
  have hs : (∫ x, ‖v x‖ ∂boxVolume l) ≤ waveMassCost P L * τ b :=
    (le_add_of_nonneg_right (integral_nonneg fun x => by positivity)).trans hm
  have hF₀ : 0 ≤ Fb := (norm_nonneg _).trans (hF 0)
  have hG₀ : 0 ≤ Gb := (norm_nonneg _).trans (hG 0)
  have hi : Integrable (fun x => ‖v x‖) (boxVolume l) :=
    hv.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨h₁, h₂, _⟩ := drift_exponents hb
  refine ⟨?_, ?_, ?_⟩
  · calc tensorMass (boxVolume l) T
        ≤ 3 * Fb * ∫ x, ‖v x‖ ∂boxVolume l := by
          rw [← integral_const_mul]
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.const_mul _)
            (ae_of_all _ fun x => ?_)
          have he : tensorValue T x =
              tensorValue (outerTensor v (u - fun _ => u y)) x + tensorValue (outerTensor u v) x := rfl
          calc ‖tensorValue T x‖
              ≤ ‖v x‖ * ‖u x - u y‖ + ‖u x‖ * ‖v x‖ := by
                rw [he]; exact (norm_add_le _ _).trans_eq (by rw [norm_outerTensor, norm_outerTensor]; rfl)
            _ ≤ ‖v x‖ * (Fb + Fb) + Fb * ‖v x‖ := by
                gcongr
                · exact (norm_sub_le _ _).trans (add_le_add (hF x) (hF y))
                · exact hF x
            _ = 3 * Fb * ‖v x‖ := by ring
      _ ≤ 3 * Fb * (waveMassCost P L * τ b) := by gcongr
      _ = 3 * F * waveMassCost P L * b^(-driftEnergyDecay) := by rw [← h₁]; ring
  · calc physicalL1 l⁻¹ (physicalDiv l⁻¹ T)
        ≤ Gb * ((∫ x, ‖v x‖ ∂boxVolume l) +
            ∫ x, flatDist x y / l * ‖spatialGradient l⁻¹ v x‖ ∂boxVolume l) := by
          have hc : SmoothSlice (u - fun _ => u y) := fun i => (hu i).sub contDiff_const
          have hc₀ : divergenceX (u - fun _ => u y) = 0 := by
            have hconst : SmoothSlice (fun _ => u y) := fun _ => contDiff_const
            rw [divergenceX_sub hu hconst, hu₀]; ext x; simp [divergenceX, partialX]
          have hj : Integrable (fun x => flatDist x y / l * ‖spatialGradient l⁻¹ v x‖) (boxVolume l) :=
            (((continuous_flatDist y).div_const l).mul
              (continuous_spatialGradient l⁻¹ hv).norm).integrable_of_hasCompactSupport (.of_compactSpace _)
          rw [physicalL1_boxVolume (inv_pos.mpr hl), inv_inv, ← integral_add hi hj, ← integral_const_mul]
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((hi.add hj).const_mul _) (ae_of_all _ fun x => ?_)
          have hlip := gradient_lipschitz (inv_pos.mpr hl) hu hG y x
          rw [flatDist_comm] at hlip
          calc ‖physicalDiv l⁻¹ T x‖
              ≤ ‖physicalAdvection l⁻¹ (u - fun _ => u y) v x‖ + ‖physicalAdvection l⁻¹ v u x‖ := by
                dsimp only [T]
                rw [driftStress, physicalDiv_add (smooth_outerTensor hv hc) (smooth_outerTensor hu hv),
                  physicalDiv_outer hv hc hc₀, physicalDiv_outer hu hv hv₀, Pi.add_apply]
                exact norm_add_le _ _
            _ ≤ (l⁻¹ * Gb * flatDist x y) * ‖spatialGradient l⁻¹ v x‖ + ‖v x‖ * Gb := by
                gcongr
                · exact (norm_advection l⁻¹ (u - fun _ => u y) v x).trans (by gcongr; exact hlip)
                · exact (norm_advection l⁻¹ v u x).trans (by gcongr; exact hG x)
            _ = Gb * (‖v x‖ + flatDist x y / l * ‖spatialGradient l⁻¹ v x‖) := by field_simp; ring
      _ ≤ Gb * (waveMassCost P L * τ b) := by gcongr
      _ = G * waveMassCost P L * b^(-driftForceDecay) := by rw [← h₂]; ring
  · have he := inner_le_top (inv_pos.mpr hl) hv hF
    rw [physicalL1_boxVolume (inv_pos.mpr hl), inv_inv] at he
    simp_rw [real_inner_comm (v _) (u _)]
    calc _ ≤ (∫ x, ‖v x‖ ∂boxVolume l) * Fb := he
      _ ≤ (waveMassCost P L * τ b) * Fb := by gcongr
      _ = F * waveMassCost P L * b^(-driftEnergyDecay) := by rw [← h₁]; ring

end

/-!
## Pulse Pairing

Energy pairing between a zero-mean divergence-free field and a pulse. Moving the projection onto the test field restricts control to values on the input ball,
eliminating logarithms from long velocity tails. Kernel radii, amplitudes, and directions of new and prior pulses may all differ.
-/

section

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

theorem local_pair_bound (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (hu : SmoothSlice u) (hum : (∫ t, u t ∂dx) = 0) (hud : divergenceX u = 0)
    (hF : ∀ t, flatDist t x < l*r*(1+K.rOut) → ‖u t‖ ≤ F) (A : ℝ) :
    |∫ t, ⟪u t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤ 2*π * (|A| * r^3) * F := by
  have hk' : l * r * K.rOut < 1 / 2 := by linarith [mul_pos hl hr]
  have hs := inputProfile_smooth hl hr hk' ξ x
  have hi : Integrable (fun t => ‖(A • inputProfile l r K ξ x) t‖) (boxVolume l) :=
    (hs.smul A).continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_boxVolume hl, ← inputProfile_leray hl hr hk', ← leray_smul hs,
    ← integral_inner_leray_self_adjoint hu (hs.smul A), leray_eq_self hum hud,
    ← integral_boxVolume hl, ← inputProfile_mass hl hr hk hξ x A, ← integral_mul_const,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mul_const F) (ae_of_all _ fun t => ?_)
  rcases lt_or_ge (flatDist t x) (l * r * (1 + K.rOut)) with ht | ht
  · rw [mul_comm]
    exact (norm_inner_le_norm _ _).trans (by gcongr; exact hF t ht)
  simp [inputProfile_zero hl hr K ξ x t ht]

@[expose] def crossValueCost : ℝ := 2 * π * (2^3 * valueTailCost greenCost)

theorem crossValueCost_pos : 0 < crossValueCost := by
  have := value_cost_pos; unfold crossValueCost; positivity

variable {P Q : ℝ}

variable [CriticalNS.Scale.Exponents]

theorem new_pair_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hcore : r*(1+K.rOut) ≤ separation b/2)
    (hsep : l * separation b ≤ flatDist x y)
    (hA : |A| * r^3 ≤ P * τ b) (hB : |B| * s^3 ≤ Q * τ b) :
    |∫ t, ⟪(B • profile l s K' η y) t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      crossValueCost * P * Q * b^(-pairValueDecay) := by
  have hd := separation_pos hb
  have hk' : l * s * K'.rOut < 1 / 2 := by nlinarith [mul_pos hl hs]
  have hc := crossValueCost_pos
  have hP : 0 ≤ P * τ b := (by positivity : 0 ≤ |A| * r^3).trans hA
  calc _ ≤ 2 * π * (|A| * r^3) *
          (valueTailCost greenCost * (|B| * s^3) / (separation b / 2)^3) := by
        refine local_pair_bound hl hr hk hξ ((smooth_profile hl hs hk' η y).smul B)
          (wave_mean hl hs hk' η y B) (wave_solenoidal hl hs hk' η y B) (fun t ht => ?_) A
        have hty : separation b / 2 ≤ s + flatDist t y / l := by
          have htri := flatDist_triangle x t y; rw [flatDist_comm x t] at htri
          linarith [(le_div_iff₀ hl).mpr (by nlinarith : separation b / 2 * l ≤ flatDist t y)]
        have := value_cost_pos
        calc ‖(B • profile l s K' η y) t‖
            = |B| * ‖profile l s K' η y t‖ := by rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
          _ ≤ |B| * (valueTailCost greenCost * s^3 / (s + flatDist t y / l)^3) := by
              gcongr; exact profile_tail hl hs hs' hK' hη y t
          _ = valueTailCost greenCost * (|B| * s^3) / (s + flatDist t y / l)^3 := by ring
          _ ≤ valueTailCost greenCost * (|B| * s^3) / (separation b / 2)^3 := by gcongr
    _ = crossValueCost * (|A| * r^3) * (|B| * s^3 / separation b ^ 3) := by
        unfold crossValueCost; ring
    _ ≤ crossValueCost * (P * τ b) * (Q * τ b / separation b ^ 3) := by gcongr
    _ = crossValueCost * P * Q * b^(-pairValueDecay) := by rw [← pair_value_exponent hb]; ring

end

/-!
## Pulse Slope

Time derivative of a single pulse at a given instant. Here A' acts only on the amplitude, while translation speed also includes the broad drift at the center;
l is the reciprocal physical period.
-/

section

@[expose] def inputSlope (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (p : Torus)
    (A A' : ℝ) (V : Slice) :=
  A' • inputProfile l r K ξ p - l • along (A • ξ + V p) (A • inputProfile l r K ξ p)

variable {l r : ℝ} {K : Hill.Kernel}

theorem smooth_inputSlope (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (p : Torus) (A A' : ℝ) (V : Slice) :
    SmoothSlice (inputSlope l r K ξ p A A' V) := by
  have hi := inputProfile_smooth hl hr hk ξ p
  exact (hi.smul A').sub ((smooth_along (hi.smul A) _).smul l)

/-!
## Pulse Equation

Instantaneous equation of a single pulse. The constant vector in the translation speed is isolated inside the transport tensor.
The periodic travel formula cancels the self-directional derivative, leaving the input amplitude derivative and the divergence of the profile error.
-/

open CriticalNS.Scheme

variable {l r A A' : ℝ} {K : Hill.Kernel} {ξ : Vec} {M : TensorField} {u : Slice}

def movedTensor (p : Torus) (M : TensorField) : TensorField := fun i j x => M i j (x-p)

private theorem projected_moved (hM : SmoothTensor M) (l A : ℝ) (p : Torus) :
    leray (physicalDiv l⁻¹ (A • movedTensor p M)) =
      l • A • fun x => leray (tensorDiv M) (x-p) := by
  have hm : SmoothTensor (movedTensor p M) := fun i j => by
    unfold movedTensor; simpa only [sub_eq_add_neg] using smooth_translate (hM i j) (-p)
  have hd : tensorDiv (movedTensor p M) = fun x => tensorDiv M (x-p) := by
    ext x i; rw [tensorDiv_apply, tensorDiv_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold movedTensor; simp only [sub_eq_add_neg]
    exact congrFun (partialX_translate (M i j) (-p) j) x
  rw [physicalDiv, inv_inv, leray_smul (smoothTensor_smul hm A).div, tensorDiv_smul hm,
    leray_smul hm.div, hd]
  simp only [sub_eq_add_neg, leray_translate hM.div]

@[expose] def pulseTransport (u : Slice) (c : Vec) :=
  outerTensor u u + outerTensor u (fun _ => c)

theorem smooth_pulseTransport (hu : SmoothSlice u) (c : Vec) :
    SmoothTensor (pulseTransport u c) :=
  smoothTensor_add (smooth_outerTensor hu hu) (smooth_outerTensor hu (fun _ => contDiff_const))

theorem pulse_equation (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hξ : ‖ξ‖ = 1) (p : Torus) (A A' : ℝ) (V : Slice) :
    let w := A • profile l r K ξ p
    leray (inputSlope l r K ξ p A A' V) +
      leray (physicalDiv l⁻¹ (pulseTransport w (V p))) =
    leray (A' • inputProfile l r K ξ p) +
      leray (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) := by
  intro w
  have ha := mul_pos hl hr; have hs := smooth_profile hl hr hk ξ p
  have hw : SmoothSlice w := hs.smul A
  have hw₀ : leray w = w :=
    leray_eq_self (wave_mean hl hr hk ξ p A) (wave_solenoidal hl hr hk ξ p A)
  have hi := inputProfile_smooth hl hr hk ξ p
  have htrans : physicalDiv l⁻¹ (pulseTransport w (V p)) =
      physicalDiv l⁻¹ (outerTensor w w) + l • along (V p) w := by
    have hc : SmoothSlice (fun _ => V p) := fun _ => contDiff_const
    have he : outerTensor w (fun _ => V p) = directionalTensor w (V p) := by
      ext i j x; exact mul_comm _ _
    rw [pulseTransport, physicalDiv_add (smooth_outerTensor hw hw) (smooth_outerTensor hw hc), he,
      physicalDiv, physicalDiv, tensorDiv_directionalTensor hw, inv_inv]
  have houter : outerTensor w w = A^2 • movedTensor p (squareTensor (periodVelocity (l*r) K ξ)) := by
    ext i j x; simp only [w, profile, squareTensor, movedTensor, outerTensor, Pi.smul_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  have halong : along (A • ξ) w = A^2 • fun x => along ξ (periodVelocity (l*r) K ξ) (x-p) := by
    ext x i
    rw [along_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, along_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : partialX j (fun z => profile l r K ξ p z i) x =
        partialX j (fun z => periodVelocity (l*r) K ξ z i) (x-p) :=
      congrArg (fun f : Slice => f x i) (partialSlice_center _ _ j)
    simp only [w, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, partialX_const_mul (hs i), he]; ring
  have hd : SmoothSlice (physicalDiv l⁻¹ (outerTensor w w)) := (smooth_outerTensor hw hw).div.smul _
  rw [htrans, leray_add hd ((smooth_along hw _).smul l), leray_smul (smooth_along hw _),
    leray_along hw, hw₀, inputSlope, leray_sub (hi.smul A') ((smooth_along (hi.smul A) _).smul l),
    leray_smul hi, leray_smul (smooth_along (hi.smul A) _), leray_along (hi.smul A),
    leray_smul hi, inputProfile_leray hl hr hk,
    show along (A • ξ + V p) w = along (A • ξ) w + along (V p) w by
      simp only [along, PiLp.add_apply, add_smul, Finset.sum_add_distrib], smul_add,
    houter, projected_moved (smooth_squareTensor (smooth_periodVelocity ha hk ξ)), halong,
    show shiftedError l r K ξ p A = A^2 • movedTensor p (periodError (l*r) K ξ) by rfl,
    projected_moved (smooth_periodError ha hk hξ), sub_eq_iff_eq_add'.mp (periodic_travel_error ha hk hξ)]
  funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_add]; abel

theorem pulse_equation_pair (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hξ : ‖ξ‖ = 1) (p : Torus) (A A' : ℝ) (V : Slice) (φ : SpatialTest) :
    let w := A • profile l r K ξ p
    boxPair l⁻¹ φ (leray (inputSlope l r K ξ p A A' V)) +
      boxPair l⁻¹ φ (physicalDiv l⁻¹ (pulseTransport w (V p))) =
    boxPair l⁻¹ φ (A' • inputProfile l r K ξ p) +
      boxPair l⁻¹ φ (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) := by
  intro w
  have hT : SmoothSlice (physicalDiv l⁻¹ (pulseTransport w (V p))) :=
    (smooth_pulseTransport ((smooth_profile hl hr hk ξ p).smul A) _).div.smul _
  have hQ : SmoothSlice (physicalDiv l⁻¹ (shiftedError l r K ξ p A)) :=
    (smooth_shiftedError hl hr hk hξ p A).div.smul _
  have hI := (inputProfile_smooth hl hr hk ξ p).smul A'
  have he := congrArg (boxPair l⁻¹ φ) (pulse_equation hl hr hk hξ p A A' V)
  rwa [boxPair_add _ _ (smooth_leray (smooth_inputSlope hl hr hk ξ p A A' V)) (smooth_leray hT),
    boxPair_add _ _ (smooth_leray hI) (smooth_leray hQ), boxPair_leray (inv_pos.mpr hl) _ hT,
    boxPair_leray (inv_pos.mpr hl) _ hI, boxPair_leray (inv_pos.mpr hl) _ hQ] at he

end

/-!
## Pulse Translate

Realized time derivative of a pulse with drift. Translate an arbitrary smooth profile on the torus first,
then substitute the Euclidean center equation. The length factor l of translated coordinates appears only once.
-/

section

open scoped ContDiff

open Rotations
variable {l r a b t d : ℝ} {u : Slice} {X : ℝ → Vec} {A : ℝ → ℝ}
    {K : Hill.Kernel} {V : Velocity} {ξ : Vec}

@[expose] def shifted (u : Slice) (p : Torus) : Slice := fun x => u (x-p)

private theorem shifted_partial (u : Slice) (p : Torus) (j : Axis) :
    partialSlice j (shifted u p) = shifted (partialSlice j u) p := by
  ext x i
  simpa only [partialSlice_apply, shifted, sub_eq_add_neg] using
    congrFun (partialX_translate (fun y => u y i) (-p) j) x

theorem shifted_partials (u : Slice) (p : Torus) (L : List Axis) :
    partialsSlice L (shifted u p) = shifted (partialsSlice L u) p := by
  induction L with
  | nil => rfl
  | cons j L ih => rw [partialsSlice_cons, ih, shifted_partial, partialsSlice_cons]

theorem along_smul_input (hu : SmoothSlice u) (A : ℝ) (v : Vec) :
    along v (A • u) = A • along v u := by
  simp only [along, partialSlice_smul hu, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

@[expose] def movingInput (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (A : ℝ → ℝ) (X : ℝ → Vec)
    (s : ℝ) : Slice := A s • inputProfile l r K ξ (scaledWrap l (X s))

theorem movingInput_derivative (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hX : CenterMotion l (Icc a b) V A ξ X) (ht : t ∈ Ioo a b) (hA : HasDerivAt A d t)
    (x : Torus) :
    HasDerivAt (fun s => movingInput l r K ξ A X s x)
      (inputSlope l r K ξ (scaledWrap l (X t)) (A t) d (V t) x) t := by
  set u := periodInput (l * r) K ξ; set p := scaledWrap l (X t); set v := A t • ξ + V t p
  have hu : SmoothSlice u := smooth_periodInput (mul_pos hl hr) hk ξ
  have hsh : HasDerivAt (fun s => shifted u (scaledWrap l (X s)) x) (-(l • along v (shifted u p) x)) t := by
    have hf : ContDiff ℝ ∞ (u ∘ wrap) :=
      ContDiff.comp (g := fun y => u (project y)) hu.contDiff PiLp.contDiff_ofLp
    have hdt : HasDerivAt (fun s => rep x - l • X s) (-(l • v)) t := by
      simpa [v, p] using (((hX.interior ht).const_smul l).hasFDerivAt.const_sub (rep x)).hasDerivAt
    have hcomp := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hdt
    have hfd (y w : Vec) : fderiv ℝ (u ∘ wrap) y w = along w u (wrap y) := by
      rw [← congrArg (fderiv ℝ (u ∘ wrap) y) (axis_decomposition w)]
      simp only [map_sum, map_smul, fderiv_wrap_axis hu, along, Finset.sum_apply, Pi.smul_apply]
    have hsa (q : Torus) (w : Vec) : along w (shifted u q) = shifted (along w u) q := by
      funext z; simp only [along, Finset.sum_apply, Pi.smul_apply, shifted_partial]; rfl
    rw [map_neg, map_smul, hfd] at hcomp
    simp only [Function.comp_def, wrap_sub, wrap_rep] at hcomp
    rwa [hsa]
  refine (hA.smul hsh).congr_deriv ?_
  change _ = d • shifted u p x - l • along v (A t • shifted u p) x
  have hsm : SmoothSlice (shifted u p) := fun i => by
    simpa only [shifted, sub_eq_add_neg] using smooth_translate (hu i) (-p)
  rw [along_smul_input hsm, Pi.smul_apply, smul_neg, smul_comm (A t)]; abel

end

/-!
## Pulse Extension

Zero extension outside windows and local overlap. Global moduli are controlled by the instantaneous overlap of closed windows,
without summing active sets at both endpoints.
-/

section

open scoped ContDiff

open scoped NNReal

theorem pulse_extension {F : Type*} [NormedAddCommGroup F]
    {u : ℝ → F} {a b : ℝ} {C : ℝ≥0} (hab : a ≤ b)
    (h : LipschitzOnWith C u (Icc a b))
    (hzero : ∀ t, t ≤ a ∨ b ≤ t → u t = 0) : LipschitzWith C u := by
  have he (t : ℝ) : u (projIcc a b hab t) = u t := by
    rcases le_or_gt t a with ht | ht
    · rw [projIcc_of_le_left hab ht, hzero a (.inl le_rfl), hzero t (.inl ht)]
    rcases le_or_gt b t with ht' | ht'
    · rw [projIcc_of_right_le hab ht', hzero b (.inr le_rfl), hzero t (.inr ht')]
    rw [projIcc_of_mem hab ⟨ht.le, ht'.le⟩]
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  calc dist (u s) (u t) = dist (u (projIcc a b hab s)) (u (projIcc a b hab t)) := by rw [he, he]
    _ ≤ C * dist (projIcc a b hab s) (projIcc a b hab t) :=
        h.dist_le_mul _ (projIcc a b hab s).property _ (projIcc a b hab t).property
    _ ≤ C * dist s t := by
        gcongr; simpa using! (LipschitzWith.projIcc hab).dist_le_mul s t

end

end CriticalNS.Pulse

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Pulse.entryMassCost > 0`. -/
@[positivity CriticalNS.Pulse.entryMassCost]
meta def evalPulseEntryMassCost : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Pulse.entryMassCost) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Pulse.entryMassCost_pos))
  | _, _, _ => throwError "not Pulse.entryMassCost"

/-- `positivity` extension: `Pulse.entrySlopeCost > 0`. -/
@[positivity CriticalNS.Pulse.entrySlopeCost]
meta def evalPulseEntrySlopeCost : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Pulse.entrySlopeCost) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Pulse.entrySlopeCost_pos))
  | _, _, _ => throwError "not Pulse.entrySlopeCost"

/-- `positivity` extension: `Pulse.farValueCost > 0`. -/
@[positivity CriticalNS.Pulse.farValueCost]
meta def evalPulseFarValueCost : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Pulse.farValueCost) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Pulse.farValueCost_pos))
  | _, _, _ => throwError "not Pulse.farValueCost"

/-- `positivity` extension: `Pulse.farFirstCost > 0`. -/
@[positivity CriticalNS.Pulse.farFirstCost]
meta def evalPulseFarFirstCost : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Pulse.farFirstCost) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Pulse.farFirstCost_pos))
  | _, _, _ => throwError "not Pulse.farFirstCost"

/-- `positivity` extension: `Pulse.crossValueCost > 0`. -/
@[positivity CriticalNS.Pulse.crossValueCost]
meta def evalPulseCrossValueCost : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Pulse.crossValueCost) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Pulse.crossValueCost_pos))
  | _, _, _ => throwError "not Pulse.crossValueCost"

end Mathlib.Meta.Positivity
