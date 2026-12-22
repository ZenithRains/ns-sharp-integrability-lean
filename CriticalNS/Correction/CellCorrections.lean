module

public import CriticalNS.Correction.BogovskiiRays
public import CriticalNS.Correction.CellMisfits
public import CriticalNS.Correction.DampedAdvection
public import CriticalNS.Correction.PositionTails
public import CriticalNS.Correction.ProjectedGreen
public import CriticalNS.Vortex.ImpulsePaths
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalNS.Transport.AnnularHeat

/-!
# Pulse Norms, Ideal Cell Laws, Corrected Cell Averages, and Damped Stress Bounds

Monograph chapter `CriticalNS.Correction.CellCorrections` consolidating 11 topological layer sections.
-/

public section
noncomputable section

section Shard_PulseNorms

/-!
Velocity moments, gradients, and viscous terms for the actual pulses in §4.
Periodic-copy errors are harmonic and vanish upon taking the Laplacian, so the second-order mass uses only the central copy.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Bogovskii Damped HarmonicMean
open scoped Real ContDiff

variable {a l r b A : ℝ} {K : Hill.Kernel} {ξ : Vec}

/-! Cancellation of the Laplacian for all Green corrections on the central cube. -/
private theorem laplacian_center_eq (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4)
    (hξ : ‖ξ‖ = 1) {x : Vec} (hx : x ∈ cube) :
    laplacianSlice (periodVelocity a K ξ) (wrap x) = ∑ j, centerSecond a K ξ j j x := by
  ext i
  have hi : inside x := fun i => (cube_coord hx i).trans_lt (by norm_num)
  have hh := defect_harmonic ha hk hξ hi i
  have hk' : a*K.rOut < 1/2 := by linarith
  have hd (j : Axis) :
      dir (axis j) (dir (axis j) (defect a K ξ i)) x =
        partialX j (partialX j (fun z => periodVelocity a K ξ z i)) (wrap x) -
          centerSecond a K ξ j j x i := by
    have he := defect_dirs ha hk' ξ i [j,j] x
    have hs : ContDiff ℝ ∞ (fun y => average K (V ξ) y i) :=
      (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.comp (smooth_V K ξ)
    rw [funext (component_average K ξ i), scaled_dirs hs, dirs_coord (smooth_V K ξ),
      Pi.smul_apply, scaled] at he
    exact he
  unfold euclideanLaplace at hh
  simp_rw [hd, Finset.sum_sub_distrib] at hh
  rw [laplacianSlice_apply]
  let L := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  change laplacianX (fun z => periodVelocity a K ξ z i) (wrap x) = L (∑ j, centerSecond a K ξ j j x)
  rw [map_sum]
  exact sub_eq_zero.mp hh

private theorem laplacian_center_mass (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖laplacianSlice (periodVelocity a K ξ) x‖ ∂dx) ≤ 3 * hessianConstant * a := by
  have hi (j : Axis) : IntegrableOn (fun x => ‖centerSecond a K ξ j j x‖) cube :=
    (centerSecond_integrable ha hξ K j j).norm.integrableOn
  rw [integral_wrap]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum Finset.univ (fun j _ => hi j))
    ((ae_restrict_mem cube_measurable).mono fun x hx => ?_)).trans ?_
  · dsimp only
    rw [laplacian_center_eq ha hk hξ hx]
    exact norm_sum_le _ _
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine (Finset.sum_le_sum fun j _ => centerSecond_mass ha hξ K j j).trans_eq ?_
  simp [Axis]
  ring

theorem integral_box_center (hl : 0 < l) (f : Torus → ℝ) (y : Torus) :
    (∫ x, f (x-y) ∂boxVolume l) = ∫ x, f x ∂boxVolume l := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  rw [integral_boxVolume hl, integral_boxVolume hl, integral_sub_right_eq_self]

private theorem profile_laplacian (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y x : Torus) :
    physicalLaplace l⁻¹ (profile l r K ξ y) x =
      l^2 • laplacianSlice (periodVelocity (l*r) K ξ) (x-y) := by
  rw [physicalLaplace, Pi.smul_apply, inv_pow, inv_inv]
  congr 1
  ext i
  simp only [laplacianSlice_apply, profile, sub_eq_add_neg]
  exact congrFun (laplacianX_translate (fun z => periodVelocity (l*r) K ξ z i) (-y)) x

private theorem profile_laplacian_mass (hl : 0 < l) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) ≤ 1/4) (hξ : ‖ξ‖ = 1) (y : Torus) :
    (∫ x, ‖physicalLaplace l⁻¹ (profile l r K ξ y) x‖ ∂boxVolume l) ≤
      3 * hessianConstant * r := by
  simp_rw [profile_laplacian, norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
  rw [integral_const_mul, integral_box_center hl
    (fun x => ‖laplacianSlice (periodVelocity (l*r) K ξ) x‖), integral_boxVolume hl,
    ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (laplacian_center_mass (mul_pos hl hr) hk hξ)
    (by positivity : 0 ≤ l^2 * (l^3)⁻¹)).trans_eq (by field_simp)

private theorem profile_mass_moment (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) :
    (∫ x, ‖profile l r K ξ y x‖ ∂boxVolume l) +
      (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ (profile l r K ξ y) x‖ ∂boxVolume l) ≤
      4*π * velocityCost * r^3 * profileLog (l*r) := by
  have ha := mul_pos hl hr
  have he (x : Torus) : flatDist x y/l * ‖spatialGradient l⁻¹ (profile l r K ξ y) x‖ =
      flatDist (x-y) 0 * ‖spatialGradient 1 (periodVelocity (l*r) K ξ) (x-y)‖ := by
    rw [profile_gradient_eq, norm_smul, Real.norm_of_nonneg hl.le, centered_dist]
    field_simp
  simp_rw [he, profile]
  rw [integral_box_center hl (fun t => ‖periodVelocity (l*r) K ξ t‖),
    integral_box_center hl (fun t => flatDist t 0 * ‖spatialGradient 1 (periodVelocity (l*r) K ξ) t‖),
    integral_boxVolume hl, integral_boxVolume hl, ← mul_add]
  refine (mul_le_mul_of_nonneg_left ((green_comparison ha hr' hK hξ).massw_unit ha hr' hK hξ)
    (by positivity)).trans_eq ?_
  unfold velocityCost
  field_simp

@[expose] def profileSlopeCost := 4*π/3 * gradientTailCost greenCost

theorem profileSlopeCost_pos : 0 < profileSlopeCost :=
  mul_pos (by positivity) gradient_cost_pos

private theorem profile_gradient_mass (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) :
    (∫ x, ‖spatialGradient l⁻¹ (profile l r K ξ y) x‖ ∂boxVolume l) ≤
      profileSlopeCost * r^2 * (1/(l*r+1))^3 := by
  have ha := mul_pos hl hr
  simp_rw [profile_gradient_eq, norm_smul, Real.norm_of_nonneg hl.le]
  rw [integral_const_mul, integral_box_center hl
    (fun t => ‖spatialGradient 1 (periodVelocity (l*r) K ξ) t‖), integral_boxVolume hl,
    ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((green_comparison ha hr' hK hξ).gradient_mass_unit ha hr' hK hξ)
    (by positivity)).trans_eq ?_
  unfold profileSlopeCost
  field_simp

theorem spatialGradient_smul {u : Slice} (hu : SmoothSlice u) (D A : ℝ) (x : Torus) :
    spatialGradient D (A • u) x = A • spatialGradient D u x := by
  ext i : 1
  rw [PiLp.smul_apply, spatialGradient_apply, spatialGradient_apply, partialSlice_smul hu,
    Pi.smul_apply, smul_comm]

theorem wave_mass_moment (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    let u := A • profile l r K ξ y
    (∫ x, ‖u x‖ ∂boxVolume l) +
      (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤
      4*π * velocityCost * (|A| * r^3) * profileLog (l*r) := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y
  dsimp only
  simp_rw [spatialGradient_smul hs, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_left_comm (flatDist _ _/l) |A|, integral_const_mul]
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (profile_mass_moment hl hr hr' hK hξ y)
    (abs_nonneg A)).trans_eq (by ring)

theorem wave_gradient_mass (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    (∫ x, ‖spatialGradient l⁻¹ (A • profile l r K ξ y) x‖ ∂boxVolume l) ≤
      profileSlopeCost * (|A| * r^2) * (1/(l*r+1))^3 := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y
  simp_rw [spatialGradient_smul hs, norm_smul, Real.norm_eq_abs, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (profile_gradient_mass hl hr hr' hK hξ y)
    (abs_nonneg A)).trans_eq (by ring)

theorem wave_laplacian_mass (hl : 0 < l) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) ≤ 1/4) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    (∫ x, ‖physicalLaplace l⁻¹ (A • profile l r K ξ y) x‖ ∂boxVolume l) ≤
      3 * hessianConstant * (|A| * r) := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by linarith : l*r*K.rOut < 1/2) ξ y
  have he : physicalLaplace l⁻¹ (A • profile l r K ξ y) =
      A • physicalLaplace l⁻¹ (profile l r K ξ y) := by
    rw [physicalLaplace, physicalLaplace, laplacianSlice_smul hs, smul_comm]
  rw [he]
  simp_rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (profile_laplacian_mass hl hr hk hξ y)
    (abs_nonneg A)).trans_eq (by ring)

theorem wave_top (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) (x : Torus) :
    let u := A • profile l r K ξ y
    ‖u x‖ ≤ valueTailCost greenCost * |A| ∧
      ‖spatialGradient l⁻¹ u x‖ ≤ gradientTailCost greenCost * (|A| / r) := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y
  dsimp only
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, spatialGradient_smul hs, norm_smul,
    Real.norm_eq_abs]
  exact ⟨(mul_le_mul_of_nonneg_left (profile_top hl hr hr' hK hξ y x)
    (abs_nonneg A)).trans_eq (by ring), (mul_le_mul_of_nonneg_left
      (profile_gradient_top hl hr hr' hK hξ y x) (abs_nonneg A)).trans_eq (by ring)⟩

private theorem wave_older (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) {M : ℝ} (hA : |A| * r ≤ M) (y x : Torus) :
    let u := A • profile l r K ξ y
    let ρ := flatDist x y/l
    ‖u x‖ + (r+ρ) * ‖spatialGradient l⁻¹ u x‖ ≤
      velocityCost * (M/r) * (1+ρ/r)⁻¹ ^ 3 := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y
  have hd := div_nonneg (flatDist_nonneg x y) hl.le
  have hρ := add_pos_of_pos_of_nonneg hr hd
  have hu := velocityCost_pos
  dsimp only
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, spatialGradient_smul hs, norm_smul,
    Real.norm_eq_abs, mul_left_comm (r+_) |A|, ← mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add (profile_tail hl hr hr' hK hξ y x)
    (mul_le_mul_of_nonneg_left (profile_gradient_tail hl hr hr' hK hξ y x) hρ.le))
    (abs_nonneg A)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr hA) hu.le) (by positivity))
  rw [show 1 + flatDist x y/l/r = (r+flatDist x y/l)/r by field_simp, inv_div]
  unfold velocityCost
  field_simp

end CriticalNS.Pulse

end Shard_PulseNorms

section Shard_OrbitAmplitude

/-! The compensatory amplitude is independent of direction and starting point. Nonempty types for empty primary laws lie outside the support of the probability measure;
extending such invalid inputs by zero primary weight preserves continuity over the whole option space. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Directions
open scoped NNReal ENNReal

variable {ι : Type*} {D τ η Q K Lₑ L₀ : ℝ} {d : ι → ℝ}
    {e g : ℝ → ℝ} {L T : ℝ≥0} {j : ℤ}

@[expose] def activeCell (e : ℝ → ℝ) (j : ℤ) := ∃ t : ℝ, |t-j| ≤ 1/2 ∧ 2 < e t

@[expose] def choiceLength (Q : ℝ) (d : ι → ℝ) : Unit ⊕ ι → ℝ :=
  Sum.elim (fun _ => 0) (fun i => travelLength Q (d i))

@[expose] def cellWeight (Q : ℝ) (d : ι → ℝ) (e : ℝ → ℝ) (j : ℤ) (i : Unit ⊕ ι) : ℝ :=
  open Classical in
  if activeCell e j then Pulse.weight orbitCount CV amplitudeFactor (choiceLength Q d i) else 0

@[expose] def cellAmp (Q : ℝ) (d : ι → ℝ) (τ η : ℝ) (e g : ℝ → ℝ) (j : ℤ)
    (i : Unit ⊕ ι) : ℝ → ℝ :=
  localAmp orbitCount CV τ η e g j (cellWeight Q d e j i)

theorem choiceLength_mem (Q : ℝ) (hd : ∀ i, 0 < d i) (i : Unit ⊕ ι) :
    choiceLength Q d i ∈ Icc (0:ℝ) 1 := by
  cases i with
  | inl => exact ⟨le_rfl,zero_le_one⟩
  | inr a => exact travelLength_unit Q (hd a)

theorem cellWeight_active {i : Unit ⊕ ι} (hi : cellWeight Q d e j i ≠ 0) :
    activeCell e j := by
  by_contra h
  exact hi (by simp [cellWeight,h])

theorem cellWeight_small (Q : ℝ) (hd : ∀ i, 0 < d i) (e : ℝ → ℝ)
    (j : ℤ) (i : Unit ⊕ ι) : cellWeight Q d e j i ∈ Icc (0:ℝ) (1/16) := by
  unfold cellWeight
  split
  · exact small_weight orbitCount_eq.le CV_pos (choiceLength_mem Q hd i)
      ⟨amplitudeFactor_pos.le, le_rfl⟩
  · exact ⟨le_rfl,by norm_num⟩

private theorem cellWeight_exact {i : Unit ⊕ ι} (h : activeCell e j ∨ i = Sum.inl ()) :
    cellWeight Q d e j i = Pulse.weight orbitCount CV amplitudeFactor (choiceLength Q d i) := by
  rcases h with h|rfl
  · simp [cellWeight,h]
  · simp [cellWeight,choiceLength,Pulse.weight]

@[expose] def orbitHeight := Pulse.coefficient orbitCount CV * √10
@[expose] def orbitLip (T K Lₑ L₀ η L : ℝ) :=
  ampCost orbitCount CV T (fillCost K Lₑ L₀ η (1/16) L)

theorem cellAmp_size (ht : 0 < τ) (hη : 0 < η) (hd : ∀ i, 0 < d i)
    (hg : ∀ s, g s ≤ 10) (Q : ℝ) (e : ℝ → ℝ) (j : ℤ) (i : Unit ⊕ ι) (t : ℝ) :
    0 ≤ cellAmp Q d τ η e g j i t ∧ |cellAmp Q d τ η e g j i t| ≤ orbitHeight/τ :=
  localAmp_bound orbitCount_pos CV_pos ht hη (cellWeight_small Q hd e j i).1 e j hg t

theorem cellAmp_lip (ht : 0 < τ) (hη : 0 < η) (hs : η ≤ 1/16)
    (hk : 0 ≤ K) (hK : ∀ s t, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (hL : LipschitzWith L (fun s => primaryWindow s ^ 2)) (hT : LipschitzWith T window)
    (hd : ∀ i, 0 < d i)
    (hg : ∀ s, min (e s) 1 ≤ g s ∧ g s ≤ 10 ∧ (e s ≤ 1 → g s = e s))
    (he : ∀ s t, |e s - e t| ≤ Lₑ * |s-t|) (he' : Lₑ ≤ 1/4)
    (h₀ : ∀ s t, |g s - g t| ≤ L₀ * |s-t|) (Q : ℝ) (j : ℤ) (i : Unit ⊕ ι) :
    LipschitzWith (orbitLip T K Lₑ L₀ η L / τ^2).toNNReal (cellAmp Q d τ η e g j i) := by
  have h0 : 0 ≤ L₀ := by simpa using (abs_nonneg _).trans (h₀ 1 0)
  have h1 : 0 ≤ Lₑ := by simpa using (abs_nonneg _).trans (he 1 0)
  have hw := cellWeight_small Q hd e j i
  refine localAmp_lip orbitCount_pos CV_pos ht hη hw.1 hT (fun s => (hg s).2.1)
    (H := fillCost K Lₑ L₀ η (1/16) L) (by unfold fillCost; positivity) ?_
  intro s t
  refine (localFill_lip hη hs hk hK hL hw hg he he' h₀ cellWeight_active s t).trans ?_
  unfold fillCost
  gcongr
  exact hw.2


private theorem cellAmp_ends (ht : 0 < τ) (Q η : ℝ) (d : ι → ℝ) (e g : ℝ → ℝ) (j : ℤ)
    (i : Unit ⊕ ι) :
    cellAmp Q d τ η e g j i (τ*j - 2*τ/3) = 0 ∧
    cellAmp Q d τ η e g j i (τ*j + 2*τ/3) = 0 := localAmp_ends ht j

open ChoiceSpace

private theorem blank_support [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] {o : OptionSpace ι}
    (ho : o ∈ (optionLaw (Measure.dirac blank)).support) : kind o.1 = Sum.inl () := by
  have hc : IsClosed {o : Primary ι | kind o = Sum.inl ()} :=
    isClosed_eq kind_continuous continuous_const
  have hm := hc.measurableSet
  have hb : ∀ᵐ p ∂(Measure.dirac (blank : Primary ι)), kind p = Sum.inl () :=
    (ae_dirac_iff (a := (blank : Primary ι)) hm).mpr rfl
  have h : ∀ᵐ p ∂(optionLaw (Measure.dirac (blank : Primary ι))).map Prod.fst,
      kind p = Sum.inl () := by
    rw [optionLaw,Measure.map_fst_prod,measure_univ,one_smul,orbitLaw,completeLaw,ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hb _,Measure.ae_smul_measure hb _⟩
  exact Measure.support_subset_of_isClosed (hc.preimage continuous_fst)
    ((ae_map_iff measurable_fst.aemeasurable hm).mp h) ho

theorem supported_weight [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] {o : OptionSpace ι} {μ : Measure (Primary ι)}
    (hblank : ¬activeCell e j → μ = Measure.dirac blank)
    (ho : o ∈ (optionLaw μ).support) (Q : ℝ) (d : ι → ℝ) :
    cellWeight Q d e j (kind o.1) =
      Pulse.weight orbitCount CV amplitudeFactor (choiceLength Q d (kind o.1)) := by
  apply cellWeight_exact
  by_cases h : activeCell e j
  · exact Or.inl h
  · rw [hblank h] at ho
    exact Or.inr (blank_support ho)


end CriticalNS.Scheme

end Shard_OrbitAmplitude

section Shard_CellIdeal

/-! Pointwise-in-time, integrated, and expectation bounds for the actual compensatory amplitude and the same option family. The amplitude vanishes at the closed endpoints of the window;
time integrals run over half-open intervals (a, b] centered at τj. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale
open scoped ENNReal NNReal

variable {ι : Type*} {D B Q η U : ℝ} {d : ι → ℝ} {e g : ℝ → ℝ} {j : ℤ}

@[expose] def midpoint (B : ℝ) (j : ℤ) := τ B * (j:ℝ)

theorem edge_order (hb : 0 < B) (s : ℝ) : lowerEdge B s ≤ upperEdge B s := by
  unfold lowerEdge upperEdge
  linarith [τ_pos hb]

@[expose] def rawCell (D B Q η : ℝ) (d : ι → ℝ) (e g : ℝ → ℝ) (j : ℤ) :=
  rawOption (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j))
    (midpoint B j) D amplitudeFactor Q (τ B) B⁻¹ (cellAmp Q d (τ B) η e g j) d

@[expose] def idealCell (D : ℝ) (hb : 0 < B)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i)) :=
  orbitOption (edge_order hb (midpoint B j)) (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval)
    D amplitudeFactor Q (τ B) B⁻¹ d

@[expose] def rawBudget (U : ℝ) := 24 * (2*π*(amplitudeFactor*primaryPeak) + 2*π*U)

theorem rawCell_bound (hb : 0 < B) (hd : ∀ i, 0 < d i)
    (hU : 0 ≤ U)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (D : ℝ) (o : OptionSpace ι) :
    RawImpulse (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j)) (rawBudget U)
      (rawCell D B Q η d e g j o) (idealCell D hb hl o) := by
  have ht := τ_pos hb
  exact option_raw_scaled (edge_order hb (midpoint B j)) (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval) amplitudeFactor_pos ht
    (inv_pos.mpr hb).le hd (by unfold lowerEdge; linarith) (by unfold upperEdge; linarith)
    D Q o (hl _) (radius_rate_eq ht (τ_sq hb) hU).le

theorem idealCell_bound (hD : 0 < D) (hb : 0 < B) (hd : ∀ i, 0 < d i)
    (hη : 0 < η) (hg : ∀ s, g s ≤ 10) (hU : 0 ≤ U)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (o : OptionSpace ι) :
    forceNorm (idealCell D hb hl o) ≤ ENNReal.ofReal (orbitForce amplitudeFactor U * τ B) ∧
    stressNorm D (idealCell D hb hl o) ≤
      ENNReal.ofReal (orbitStress amplitudeFactor Q orbitHeight * τ B) := by
  have ht := τ_pos hb
  have hab := edge_order hb (midpoint B j)
  have he := cellAmp_ends ht Q η d e g j
  have hw : upperEdge B (midpoint B j) - lowerEdge B (midpoint B j) ≤ 4*τ B/3 := by
    unfold upperEdge lowerEdge
    linarith
  have hm := window_price ht hab hw (τ_sq hb) hU (hl (kind o.1))
    (fun t _ => (cellAmp_size ht hη hd hg Q e j _ t).2) amplitudeFactor Q
  have h := option_bounds hab (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun i => (he i).1) (fun i => (he i).2) hD amplitudeFactor_pos Q ht (inv_pos.mpr hb).le hd o
  exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal hm.1),h.2.trans (ENNReal.ofReal_le_ofReal hm.2)⟩


variable [TopologicalSpace ι] [DiscreteTopology ι]

theorem idealCell_continuous (hb : 0 < B)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (D : ℝ) (φ : SpatialTest) : Continuous fun o => idealCell D hb hl o φ := by
  have he := cellAmp_ends (τ_pos hb) Q η d e g j
  exact option_continuous (edge_order hb (midpoint B j)) (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun i => (he i).1) (fun i => (he i).2) D amplitudeFactor Q (τ B) B⁻¹ d φ

open ChoiceSpace
variable [Fintype ι] [MeasurableSpace ι] [BorelSpace ι]

theorem idealCell_mean (μ : Measure (Primary ι)) [IsProbabilityMeasure μ] (hb : 0 < B)
    (hl : ∀ i, LipschitzWith (U/(τ B)^2).toNNReal (cellAmp Q d (τ B) η e g j i))
    (D : ℝ) :
    meanResidual (optionLaw μ) (idealCell D hb hl) (idealCell_continuous hb hl D) =
    residualAverage (meanResidual μ (primarySource D amplitudeFactor Q (τ B) d)
      (primarySource_continuous D amplitudeFactor Q (τ B) d)) := by
  have he := cellAmp_ends (τ_pos hb) Q η d e g j
  exact option_mean_residual (edge_order hb (midpoint B j)) (fun i => (hl i).continuous)
    (fun i => (hl i).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun i => (he i).1) (fun i => (he i).2) μ D amplitudeFactor Q (τ B) B⁻¹ d


end CriticalNS.Scheme

end Shard_CellIdeal

section Shard_DampedMargins

/-!
# Public Remainders Under Both Time Schemes

Before and after dividing by d, the leading exponents are B^(−33/100) and B^(−8/25), respectively.
The truncated heat tail incurs no d⁻¹ loss, while the spatial cap and short terms retain their own powers.
Full constants depend only on admissible parameters, with no dependence on bands, specific times, or spatial support radii.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme MeasureTheory Set
open scoped ENNReal Real

variable {B d U H J C D W r X : ℝ}

@[expose] def capRate (B d H J : ℝ) := max (H * (d*sigma d) * (B^10)⁻¹) (J * sigma d * (B^2)⁻¹)

private theorem capRate_nonneg (hd : 0 < d) (hH : 0 ≤ H) (B J : ℝ) : 0 ≤ capRate B d H J := by
  have hs := sigma_pos hd
  exact le_trans (by positivity) (le_max_left _ _)

private theorem capRate_zero (B d : ℝ) : capRate B d 0 0 = 0 := by simp [capRate]

private theorem capRate_loss (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hr : 0 ≤ r) (hrX : r ≤ X) (hrd : r * (d*sigma d) ≤ 1) (B : ℝ) :
    r * capRate B d H J ≤ max (H * (B^10)⁻¹) (J * X * (B^2)⁻¹) := by
  rw [capRate,mul_max_of_nonneg _ _ hr]
  apply max_le_max
  · rw [← mul_assoc,mul_left_comm r H]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hH hrd) (by positivity)
  rw [← mul_assoc,mul_left_comm r J]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right hr (sigma_le_one d)).trans hrX) hJ) (by positivity)

@[expose] def errorEnvelope (B U H J D X : ℝ) :=
  max (H * (B ^ 10)⁻¹) (J * X * (B ^ 2)⁻¹) +
  D * (X * B ^ (-Scale.commutatorDecay)) + shortTransportRate B U * (X * B ^ Scale.γ₂)

private theorem errorEnvelope_nonneg (hB : 0 < B) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hD : 0 ≤ D) (hX : 0 ≤ X) (J : ℝ) :
    0 ≤ errorEnvelope B U H J D X := by
  have hs := shortTransportRate_nonneg hB hU
  unfold errorEnvelope
  exact add_nonneg (add_nonneg ((by positivity : 0 ≤ H * (B^10)⁻¹).trans (le_max_left _ _))
    (by positivity)) (by positivity)

private theorem errorRate_loss (hB : 0 < B) (hd : B^(-Scale.γ₂) ≤ d) (hU : 0 ≤ U)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hW : 0 ≤ W) (hD : 0 ≤ D)
    {D' : ℝ} (hD' : C*W+D ≤ D') (hr : 0 ≤ r) (hrX : r ≤ X) (hrd : r * (d*sigma d) ≤ 1) :
    r * errorRate B d U (capRate B d H J) C W D ≤ errorEnvelope B U H J D' X := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hs := sigma_pos hd'
  have hX := hr.trans hrX
  have hS : 0 ≤ commutatorScale B d (3/2) := by unfold commutatorScale; positivity
  have hc := shortTransportRate_nonneg hB hU
  rw [errorRate,errorEnvelope,mul_add,mul_add,mul_left_comm r (C*W+D),
    mul_left_comm r (shortTransportRate B U)]
  exact add_le_add (add_le_add (capRate_loss hH hJ hr hrX hrd B)
    (mul_le_mul hD' (mul_le_mul hrX (commutatorScale_public hB hd).1 hS hX)
      (mul_nonneg hr hS) ((add_nonneg (mul_nonneg hC hW) hD).trans hD')))
    (mul_le_mul_of_nonneg_left (mul_le_mul hrX (inv_le_of_cutoff hB hd)
      (inv_pos.mpr hd').le hX) hc)

private theorem errorRate_public (hB : 1 ≤ B) (hd : B^(-Scale.γ₂) ≤ d) (hU : 0 ≤ U)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hW : 0 ≤ W) (hD : 0 ≤ D)
    {D' : ℝ} (hD' : C*W+D ≤ D') {M : ℝ≥0∞}
    (h : M ≤ ENNReal.ofReal (errorRate B d U (capRate B d H J) C W D)) :
    M ≤ ENNReal.ofReal (errorEnvelope B U H J D' 1) ∧
    ENNReal.ofReal d⁻¹ * M ≤ ENNReal.ofReal (errorEnvelope B U H J D' (B^Scale.γ₂)) := by
  have hB' := zero_lt_one.trans_le hB
  have hd' := (Real.rpow_pos_of_pos hB' _).trans_le hd
  have he {r X : ℝ} := errorRate_loss (r := r) (X := X) hB' hd hU hH hJ hC hW hD hD'
  refine ⟨h.trans (ENNReal.ofReal_le_ofReal ?_), (mul_le_mul_right h _).trans ?_⟩
  · simpa only [one_mul] using he (r := 1) (X := 1) zero_le_one le_rfl
      (by rw [one_mul]; exact mul_sigma_le_one hd')
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hd').le]
  exact ENNReal.ofReal_le_ofReal (he (inv_pos.mpr hd').le (inv_le_of_cutoff hB' hd)
    (by rw [inv_mul_cancel_left₀ hd'.ne']; exact sigma_le_one _))

private theorem shortTransportRate_public (hB : 1 ≤ B) (hU : 0 ≤ U) :
    shortTransportRate B U ≤
      shortConstant U * (16 * (3 / π) ^ 3 + 1) * B ^ (-(2 - Scale.α)) := by
  have hb := zero_lt_one.trans_le hB
  have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hB
    (by linarith [Scale.α_le_two_thirds] : -(1 - Scale.α) ≤ 0)
  have h₂ : (B ^ 2)⁻¹ ≤ B ^ (-(2 - Scale.α)) := by
    rw [← Real.rpow_ofNat, ← Real.rpow_neg hb.le]
    exact Real.rpow_le_rpow_of_exponent_le hB (by push_cast; linarith [Scale.half_lt_α])
  rw [shortTransportRate,mul_assoc (shortConstant U),add_mul (16*(3/π)^3),one_mul]
  apply mul_le_mul_of_nonneg_left _ (shortConstant_nonneg hU)
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) h₂
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) h₁)
    (by positivity : 0 ≤ 8*(3/π)^3)).trans_eq (by ring)

@[expose] def errorConstant (U H J D : ℝ) := max H J + D + shortConstant U * (16*(3/π)^3+1)

private theorem errorEnvelope_bound (hB : 1 ≤ B) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hJ : 0 ≤ J) {e : ℝ} (he : 0 ≤ e) (D : ℝ) :
    errorEnvelope B U H J D (B ^ e) ≤ errorConstant U H J D * B ^ (e - Scale.commutatorDecay) := by
  have hB' := zero_lt_one.trans_le hB
  have hm := shortConstant_nonneg hU
  rw [errorEnvelope, errorConstant, add_mul, add_mul, Real.rpow_sub hB',
    div_eq_mul_inv (B ^ e), ← Real.rpow_neg hB'.le]
  refine add_le_add (add_le_add (max_le ?_ ?_) le_rfl) ?_
  · apply mul_le_mul (le_max_left _ _) _ (by positivity) (le_max_of_le_left hH)
    rw [← Real.rpow_ofNat, ← Real.rpow_neg hB'.le, ← Real.rpow_add hB']
    exact Real.rpow_le_rpow_of_exponent_le hB
      (by unfold Scale.commutatorDecay; push_cast; linarith [Scale.γ₂_pos])
  · rw [mul_assoc J]
    apply mul_le_mul (le_max_right _ _) _ (by positivity) (le_max_of_le_right hJ)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_ofNat, ← Real.rpow_neg hB'.le]
    exact Real.rpow_le_rpow_of_exponent_le hB
      (by unfold Scale.commutatorDecay; push_cast; linarith [Scale.γ₂_pos])
  refine (mul_le_mul_of_nonneg_right (shortTransportRate_public hB hU) (by positivity)).trans ?_
  rw [mul_assoc (shortConstant U * _), ← Real.rpow_add hB', ← Real.rpow_add hB',
    ← Real.rpow_add hB']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
    (by unfold Scale.commutatorDecay; linarith [Scale.α_le_two_thirds, Scale.γ₂_lt_one_fifteenth]))
    (by positivity)

private theorem errorEnvelope_public (hB : 1 ≤ B) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hJ : 0 ≤ J) (D : ℝ) :
    errorEnvelope B U H J D 1 ≤ errorConstant U H J D * B ^ (-Scale.commutatorDecay) ∧
    errorEnvelope B U H J D (B ^ Scale.γ₂) ≤ errorConstant U H J D * B ^ (-Scale.commutatorForceDecay) := by
  constructor
  · simpa using errorEnvelope_bound hB hU hH hJ (le_refl 0) D
  · have h := errorEnvelope_bound hB hU hH hJ Scale.γ₂_nonneg D
    rwa [show Scale.γ₂ - Scale.commutatorDecay = -Scale.commutatorForceDecay by
      unfold Scale.commutatorDecay Scale.commutatorForceDecay; ring] at h

private theorem dampingProductCost_scale (hd : 0 < d) (B : ℝ) :
    dampingProductCost d (coarseRadius B d) =
      dampingProductCost 1 (coarseRadius B 1) := by
  simp only [dampingProductCost,coarseRadius,mul_one]
  rw [mul_comm _ d,div_mul_eq_div_div,div_self hd.ne']

private theorem sliceNorm_zero (L d : ℝ) (k : ℕ) (p : ℝ≥0∞) : sliceNorm L d k p 0 = 0 := by
  have h : SmoothSlice 0 := fun _ => contDiff_const
  simpa using sliceNorm_smul L d k p h 0

theorem cutoff_free_bound (L d r₀ B : ℝ) (v : Velocity) (a b : ℝ)
    (I : Finset ℤ) (s : ℤ → ℝ) (Y : ℤ → ℝ → Slice) (t : ℝ) :
    sliceNorm L d 1 1 (cutoffError L r₀ v a b I s (timeWeights none s) Y t) ≤
      ENNReal.ofReal (capRate B d 0 0) := by
  rw [show timeWeights none s = (fun _ _ => 1) from rfl,
    cutoffError_free,sliceNorm_zero,capRate_zero,ENNReal.ofReal_zero]

variable {o q : ℤ} {L ℓ A p c a b t z : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {Y : ℤ → ℝ → Slice} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
  {hc : c < 1/4} {w : Bands L ℓ} {T : Option ℝ}

@[expose] def longConstant (B P A p : ℝ) (hc : c < 1/4) (T : Option ℝ) (z : ℝ) : ℝ :=
  selectedCommutatorConstant B Scale.γ₂ P A p hc T z * ((2*p+c)/3)⁻¹ +
    selectedDampingConstant B Scale.γ₂ 1 P A p hc T z

theorem longConstant_nonneg (hB : 1 ≤ B) (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c)
    (hc : c < 1/4) (hz : 0 < z) (P : ℝ) (T : Option ℝ) :
    0 ≤ longConstant B P A p hc T z :=
  add_nonneg (mul_nonneg (selectedCommutatorConstant_nonneg
    (zero_lt_one.trans_le hB) hA hp hc₀ hc hz _ P T) (by positivity))
    (selectedDampingConstant_nonneg hB zero_lt_one hA hp hc₀ hc hz _ _ T)

theorem JointBound.error_public (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b) (hU : 0 ≤ U)
    (h : ∀ j : ↥(Finset.Ico o q),
      BandSource (freqBall (ℓ/L) 2) (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ √B)
    (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hcut : sliceNorm L (wavelength L w) 1 1 (cutoffError L
      (coarseRadius B (wavelength L w)) v a b (Finset.Ico o q) s (timeWeights T s) Y t)
      ≤ ENNReal.ofReal (capRate B (wavelength L w) H J)) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let E := potentialError (wavelength_pos hL w) hL (√B)⁻¹ (coarseRadius B d)
      v a b s (timeWeights T s) Y h t
    let P := selectionP I.card B L ℓ
    let K := errorConstant U H J (longConstant B P A p hc T z)
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorDecay)) ∧
    ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 E ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorForceDecay)) := by
  let d := wavelength L w
  let P := selectionP (Finset.Ico o q).card B L ℓ
  have hd : 0 < d := wavelength_pos hL w
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have he := hy.error hv hB hL hℓ hA hp hc₀ hz ho hs hm hsp hT ht hU h hΔ
    (capRate_nonneg hd hH B J) hcut
  have hC := selectedCommutatorConstant_nonneg hB' hA hp hc₀ hc hz Scale.γ₂ P T
  have hD := selectedDampingConstant_nonneg hB hd hA hp hc₀ hc hz Scale.γ₂ P T
  have hc' : 0 < (2*p+c)/3 := by positivity
  have hW := heatWindow_nonneg hc' hd (by positivity : 0 < (√B)⁻¹) ht.1
  obtain ⟨he₀,he₁⟩ := errorRate_public hB (hℓ.trans ((mem_retained hℓ').mp w.property))
    hU hH hJ hC hW hD (D' := longConstant B P A p hc T z) (by
      unfold longConstant selectedDampingConstant
      rw [dampingProductCost_scale hd]
      exact add_le_add (mul_le_mul_of_nonneg_left (heatWindow_le_inv hc' _ _ _ _) hC) le_rfl) he
  obtain ⟨hm₀,hm₁⟩ := errorEnvelope_public hB hU hH hJ (longConstant B P A p hc T z)
  exact ⟨he₀.trans (ENNReal.ofReal_le_ofReal hm₀),he₁.trans (ENNReal.ofReal_le_ofReal hm₁)⟩

end CriticalNS.Damped

end Shard_DampedMargins

section Shard_DampedStress

/-!
# Commutator Tensor of Curl and Physical Advection

Using cyclic coordinates to write a matrix B, the full commutator tensor is B + Bᵀ.
In div B, second-order terms cancel by symmetry of mixed partials, while the transpose part uses the divergence-free condition on the drift.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory

variable {u f g : Slice} {L : ℝ} {R S : TensorField}

@[expose] def physicalDiv (L : ℝ) (R : TensorField) : Slice := L⁻¹ • tensorDiv R

theorem physicalDiv_apply (L : ℝ) (R : TensorField) (x : Torus) (i : Axis) :
    physicalDiv L R x i = ∑ j, L⁻¹ * partialX j (R i j) x := by
  simp only [physicalDiv,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,tensorDiv_apply,Finset.mul_sum]

theorem physicalDiv_add (hR : SmoothTensor R) (hS : SmoothTensor S) (L : ℝ) :
    physicalDiv L (R+S) = physicalDiv L R + physicalDiv L S := by
  rw [physicalDiv, tensorDiv_add hR hS, smul_add]
  rfl

theorem physicalDiv_sum {ι : Type} [Fintype ι] {V : ι → TensorField}
    (hV : ∀ i, SmoothTensor (V i)) (L : ℝ) :
    physicalDiv L (∑ i, V i) = ∑ i, physicalDiv L (V i) := by
  simp only [physicalDiv,tensorDiv_sum hV,Finset.smul_sum]

theorem physicalDiff_apply (L : ℝ) (j : Axis) (f : Slice) (x : Torus) (i : Axis) :
    physicalDiff L j f x i = L⁻¹ * partialX j (fun y => f y i) x := rfl

private theorem physicalDiff_comm (hf : SmoothSlice f) (L : ℝ) (i j : Axis) :
    physicalDiff L i (physicalDiff L j f) = physicalDiff L j (physicalDiff L i f) := by
  ext x k
  simp only [physicalDiff_apply,partialX_const_mul ((hf k).partialX _),partialX_comm (hf k) i j]

theorem physicalCurl_apply (L : ℝ) (f : Slice) (x : Torus) (i : Axis) :
    physicalCurl L f x i =
      physicalDiff L (i+1) f x (i+2) - physicalDiff L (i+2) f x (i+1) := by
  simp only [physicalCurl,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,curlX_apply,
    physicalDiff_apply,mul_sub]

private theorem physicalDiff_div_zero (hf : divergenceX f = 0) (L : ℝ) (x : Torus) :
    (∑ j, physicalDiff L j f x j) = 0 := by
  simp only [physicalDiff_apply, ← Finset.mul_sum]
  exact (congrArg (fun a => L⁻¹ * a) (congrFun hf x)).trans (mul_zero _)

private theorem physicalDiff_solenoidal (hf : SmoothSlice f) (hz : divergenceX f = 0)
    (L : ℝ) (i : Axis) : divergenceX (physicalDiff L i f) = 0 := by
  funext x
  rw [physicalDiff,divergenceX_smul (smooth_partialSlice hf i),divergenceX_partialSlice hf,hz]
  simp [partialX]

@[expose] def outerTensor (u f : Slice) : TensorField := fun i j x => u x i * f x j

theorem smooth_outerTensor (hu : SmoothSlice u) (hf : SmoothSlice f) :
    SmoothTensor (outerTensor u f) := fun i j => ContDiff.mul (hu i) (hf j)

theorem physicalDiv_outer (hu : SmoothSlice u) (hf : SmoothSlice f) (hz : divergenceX f = 0)
    (L : ℝ) : physicalDiv L (outerTensor u f) = physicalAdvection L f u := by
  ext x i
  rw [physicalDiv_apply,physicalAdvection_coord]
  unfold outerTensor
  simp only [partialX_mul (hu _) (hf _),mul_add,Finset.sum_add_distrib]
  have h : (∑ j, L⁻¹ * (u x i * partialX j (fun y => f y j) x)) = 0 := by
    rw [← Finset.mul_sum,← Finset.mul_sum,show (∑ j, partialX j (fun y => f y j) x) = 0
      from congrFun hz x,mul_zero,mul_zero]
  rw [h,add_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem physicalDiff_advect (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ)
    (k i : Axis) (x : Torus) :
    physicalDiff L k (physicalAdvection L u f) x i =
      ∑ j, (physicalDiff L k u x j * physicalDiff L j f x i +
        u x j * physicalDiff L j (physicalDiff L k f) x i) := by
  have he : (fun y => physicalAdvection L u f y i) =
      fun y => ∑ j, u y j * physicalDiff L j f y i :=
    funext fun y => physicalAdvection_coord L u f y i
  rw [physicalDiff_apply,he,partialX_sum _ (g := fun j y => u y j * physicalDiff L j f y i)
    (fun j _ => ContDiff.mul (hu j) (smooth_physicalDiff hf L j i)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialX_mul (hu j) (smooth_physicalDiff hf L j i),physicalDiff_comm hf L j k,
    physicalDiff_apply L k u, physicalDiff_apply L k (physicalDiff L j f)]
  ring

/-! Curl commutator vector involving only first-order partial derivatives. -/
@[expose] def curlDefect (L : ℝ) (u f : Slice) : Slice := fun x => WithLp.toLp 2 fun i =>
  ∑ j, (physicalCurl L f x j * physicalDiff L j u x i +
    (physicalDiff L (i+2) u x j * physicalDiff L j f x (i+1) -
      physicalDiff L (i+1) u x j * physicalDiff L j f x (i+2)))

theorem curlDefect_eq (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ) :
    curlDefect L u f =
      physicalAdvection L u (physicalCurl L f) + physicalAdvection L (physicalCurl L f) u -
        physicalCurl L (physicalAdvection L u f) := by
  have he (j : Axis) :
      physicalDiff L j (physicalCurl L f) = physicalCurl L (physicalDiff L j f) := by
    simp only [physicalDiff,physicalCurl,partialSlice_smul (smooth_curlX hf),
      curlX_smul (smooth_partialSlice hf j),curlX_partialSlice hf]
  ext x i
  change _ = physicalAdvection L u (physicalCurl L f) x i +
    physicalAdvection L (physicalCurl L f) u x i - physicalCurl L (physicalAdvection L u f) x i
  have ha (u f : Slice) : physicalAdvection L u f x i =
      ∑ j, u x j * physicalDiff L j f x i := physicalAdvection_coord _ _ _ _ _
  rw [ha,ha,physicalCurl_apply L (physicalAdvection L u f),physicalDiff_advect hu hf,
    physicalDiff_advect hu hf,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  unfold curlDefect
  simp only
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he,physicalCurl_apply L (physicalDiff L j f),physicalDiff_comm hf L j (i+2),
    physicalDiff_comm hf L j (i+1)]
  ring

@[expose] def curlRow (L : ℝ) (u f : Slice) : TensorField := fun i j x =>
  f x (j+1) * physicalDiff L (j+2) u x i - f x (j+2) * physicalDiff L (j+1) u x i

@[expose] def curlStress (L : ℝ) (u f : Slice) : TensorField :=
  curlRow L u f + (fun i j => curlRow L u f j i)

private theorem smooth_curlRow (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ) :
    SmoothTensor (curlRow L u f) := fun i _ =>
  ContDiff.sub (ContDiff.mul (hf _) (smooth_physicalDiff hu L _ i))
    (ContDiff.mul (hf _) (smooth_physicalDiff hu L _ i))

theorem smooth_curlStress (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ) :
    SmoothTensor (curlStress L u f) :=
  smoothTensor_add (smooth_curlRow hu hf L) (fun i j => smooth_curlRow hu hf L j i)

private theorem curlStress_symmetric (L : ℝ) (u f : Slice) (i j : Axis) :
    curlStress L u f i j = curlStress L u f j i := add_comm _ _

private theorem curlRow_diff (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ)
    (x : Torus) (i j k : Axis) :
    L⁻¹ * partialX k (curlRow L u f i j) x =
      (physicalDiff L k f x (j+1) * physicalDiff L (j+2) u x i -
       physicalDiff L k f x (j+2) * physicalDiff L (j+1) u x i) +
      (f x (j+1) * physicalDiff L k (physicalDiff L (j+2) u) x i -
       f x (j+2) * physicalDiff L k (physicalDiff L (j+1) u) x i) := by
  unfold curlRow
  have h (a b : Axis) : SmoothScalar (fun z => f z a * physicalDiff L b u z i) :=
    ContDiff.mul (hf a) (smooth_physicalDiff hu L b i)
  simp only [partialX_sub (h _ _) (h _ _),partialX_mul (hf _) (smooth_physicalDiff hu L _ i)]
  simp only [physicalDiff_apply]
  ring

private theorem cyclic_product (A : Axis → Axis → ℝ) (B : Axis → ℝ) :
    (∑ j, A j (j+1) * B (j+2) - ∑ j, A j (j+2) * B (j+1)) =
    ∑ j, (A (j+1) (j+2) - A (j+2) (j+1)) * B j := by
  simp only [Fin.sum_univ_three]
  norm_num
  ring

private theorem cyclic_mixed (A : Axis → Axis → ℝ) (hA : ∀ i j, A i j = A j i)
    (B : Axis → ℝ) :
    (∑ j, B (j+1) * A j (j+2) - ∑ j, B (j+2) * A j (j+1)) = 0 := by
  simp only [Fin.sum_univ_three]
  norm_num
  rw [hA 0 1,hA 0 2,hA 1 2]
  ring

private theorem div_curlRow (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ)
    (x : Torus) (i : Axis) :
    physicalDiv L (curlRow L u f) x i =
      ∑ j, physicalCurl L f x j * physicalDiff L j u x i := by
  rw [physicalDiv_apply]
  simp only [curlRow_diff hu hf, Finset.sum_add_distrib, Finset.sum_sub_distrib,physicalCurl_apply]
  have hm := cyclic_mixed (fun j k => physicalDiff L j (physicalDiff L k u) x i)
    (fun j k => by rw [physicalDiff_comm hu L j k]) (fun j => f x j)
  rw [hm,add_zero]
  exact cyclic_product (fun j k => physicalDiff L j f x k) (fun j => physicalDiff L j u x i)

private theorem div_curlRow_transpose (hu : SmoothSlice u) (hf : SmoothSlice f) (hz : divergenceX u = 0)
    (L : ℝ) (x : Torus) (i : Axis) :
    physicalDiv L (fun j k => curlRow L u f k j) x i =
      ∑ j, (physicalDiff L (i+2) u x j * physicalDiff L j f x (i+1) -
        physicalDiff L (i+1) u x j * physicalDiff L j f x (i+2)) := by
  rw [physicalDiv_apply]
  have h (k : Axis) := physicalDiff_div_zero (physicalDiff_solenoidal hu hz L k) L x
  simp only [curlRow_diff hu hf,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,h,mul_zero,sub_zero,add_zero]
  congr 1
  all_goals exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem div_curlStress (hu : SmoothSlice u) (hf : SmoothSlice f) (hz : divergenceX u = 0)
    (L : ℝ) : physicalDiv L (curlStress L u f) = curlDefect L u f := by
  rw [curlStress,physicalDiv_add (smooth_curlRow hu hf L) (fun i j => smooth_curlRow hu hf L j i)]
  ext x i
  rw [Pi.add_apply,PiLp.add_apply,div_curlRow hu hf,div_curlRow_transpose hu hf hz,
    ← Finset.sum_add_distrib]
  rfl

end CriticalNS.Damped

end Shard_DampedStress

section Shard_CellAverage

/-! Cell averages defined against smooth divergence-free test fields. Averaged forces, stresses, and spatial localizations require only
testwise integrability on the time cell, without Bochner integration into a space of distributions. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open scoped ENNReal
variable {τ s U : ℝ} {F : ℝ → Residual}

@[expose] def CellIntegrable (τ s : ℝ) (F : ℝ → Residual) : Prop :=
  ∀ φ : SpatialTest, IntegrableOn (fun t => F t φ) (cell τ s)

private theorem cell_integrable (hU : 0 ≤ U)
    (hm : ∀ φ, AEStronglyMeasurable (fun t => F t φ) volume)
    (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal U) (τ s : ℝ) : CellIntegrable τ s F := by
  intro φ
  apply IntegrableOn.of_bound (by simp [cell]) (hm φ).restrict (U * ‖forceTest φ‖)
  filter_upwards [ae_restrict_of_ae hf] with t ht
  rw [Real.norm_eq_abs]
  exact dualSize_bound hU ht φ

private theorem cell_volume (ht : 0 ≤ τ) (s : ℝ) : volume.real (cell τ s) = τ := by
  rw [cell,Real.volume_real_Ioc,show s+τ/2-(s-τ/2) = τ by ring,max_eq_left ht]

@[expose] def cellMean (h : CellIntegrable τ s F) : Residual where
  toFun φ := τ⁻¹ * ∫ t in cell τ s, F t φ
  map_add' φ ψ := by simp only [map_add, integral_add (h φ) (h ψ), mul_add]
  map_smul' c φ := by
    simp only [map_smul,smul_eq_mul,integral_const_mul,RingHom.id_apply]
    ring

private theorem cellMean_apply (h : CellIntegrable τ s F) (φ : SpatialTest) :
    cellMean h φ = τ⁻¹ * ∫ t in cell τ s, F t φ := rfl

private theorem cellMean_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J : SpatialTest →ₗ[ℝ] X} (ht : 0 < τ) (h : CellIntegrable τ s F)
    (hU : 0 ≤ U) (hb : ∀ᵐ t ∂volume.restrict (cell τ s), dualSize J (F t) ≤ ENNReal.ofReal U) :
    dualSize J (cellMean h) ≤ ENNReal.ofReal U := by
  refine (dualSize_le_iff hU).mpr fun φ hφ => ?_
  have hm : ∀ᵐ t ∂volume.restrict (cell τ s), ‖F t φ‖ ≤ U := by
    simp only [Real.norm_eq_abs]
    exact hb.mono fun t h => (dualSize_le_iff hU).mp h φ hφ
  rw [cellMean_apply,abs_mul,abs_of_pos (inv_pos.mpr ht),← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const_ae
    (by simp [cell]) hm) (inv_pos.mpr ht).le).trans_eq ?_
  rw [cell_volume ht.le]
  field_simp

private theorem cellMean_zero (h : CellIntegrable τ s F)
    (hz : ∀ᵐ t ∂volume.restrict (cell τ s), F t = 0) : cellMean h = 0 := by
  ext φ
  rw [cellMean_apply,integral_eq_zero_of_ae (hz.mono fun t he => by rw [he];rfl),mul_zero]
  rfl

private theorem cellMean_equivariant (h : CellIntegrable τ s F)
    (he : ∀ᵐ t ∂volume.restrict (cell τ s), EquivariantResidual (F t)) :
    EquivariantResidual (cellMean h) := by
  intro g
  ext φ
  rw [pushResidual_apply,cellMean_apply,cellMean_apply]
  exact congrArg _ (integral_congr_ae (he.mono fun t h => DFunLike.congr_fun (h g) φ))

private theorem cellMean_agree {r : ℝ} (h : CellIntegrable τ s F)
    (ha : ∀ᵐ t ∂volume.restrict (cell τ s), ∀ φ ψ : SpatialTest,
      (∀ x, flatDist x 0 ≤ r → φ.val x = ψ.val x) → F t φ = F t ψ)
    (φ ψ : SpatialTest) (hφ : ∀ x, flatDist x 0 ≤ r → φ.val x = ψ.val x) :
    cellMean h φ = cellMean h ψ :=
  congrArg (τ⁻¹ * ·) (integral_congr_ae (ha.mono fun _ h => h φ ψ hφ))


end CriticalNS.Scheme

end Shard_CellAverage

section Shard_CellCorrected

/-! Construct the correction source from cell averages and expectations over full options. Half-open cells (a, b] are pointwise disjoint,
allowing the source to be set to zero outside the grid. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open scoped ENNReal
variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {τ t U P : ℝ}
    {F : ℝ → Residual} {A J : ↥I → Residual}

@[expose] def corrected (τ : ℝ) (s : ι → ℝ) (F : ℝ → Residual) (A : ↥I → Residual) (t : ℝ) :
    Residual := ∑ j : ↥I, (cell τ (s j)).indicator (fun t => F t - A j) t

theorem corrected_on (h : Spaced I s τ) (i : ↥I) (hi : t ∈ cell τ (s i)) :
    corrected τ s F A t = F t - A i := by
  rw [corrected,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),indicator_of_mem hi]
  exact fun j _ hj => indicator_of_notMem (fun hx => hj (h.unique_cell hx hi)) _

theorem corrected_off (ht : ∀ j : ↥I, t ∉ cell τ (s j)) :
    corrected τ s F A t = 0 :=
  Finset.sum_eq_zero fun j _ => indicator_of_notMem (ht j) _

private theorem corrected_action (τ : ℝ) (s : ι → ℝ) (F : ℝ → Residual) (A : ↥I → Residual)
    (φ : SpatialTest) :
    (fun t => corrected τ s F A t φ) =
      ∑ j : ↥I, (cell τ (s j)).indicator (fun t => F t φ - A j φ) := by
  funext t
  rw [corrected,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : t ∈ cell τ (s i) <;> simp [h]

theorem corrected_measurable {φ : SpatialTest}
    (hm : AEStronglyMeasurable (fun t => F t φ) volume) (τ : ℝ) (s : ι → ℝ)
    (A : ↥I → Residual) :
    AEStronglyMeasurable (fun t => corrected τ s F A t φ) volume := by
  rw [corrected_action]
  exact Finset.aestronglyMeasurable_sum _ fun j _ =>
    (hm.sub aestronglyMeasurable_const).indicator measurableSet_Ioc

theorem corrected_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : SpatialTest →ₗ[ℝ] X} (h : Spaced I s τ) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hf : dualSize L (F t) ≤ ENNReal.ofReal U)
    (ha : ∀ j, dualSize L (A j) ≤ ENNReal.ofReal P) :
    dualSize L (corrected τ s F A t) ≤ ENNReal.ofReal (U+P) := by
  by_cases ht : ∃ i : ↥I, t ∈ cell τ (s i)
  · obtain ⟨i,hi⟩ := ht
    rw [corrected_on h i hi]
    exact dual_sub hU hP hf (ha i)
  push Not at ht
  rw [corrected_off ht]
  exact (dualSize_le_iff (add_nonneg hU hP)).mpr fun φ _ => by simp [add_nonneg hU hP]

theorem corrected_equivariant (he : EquivariantResidual (F t))
    (ha : ∀ i, EquivariantResidual (A i)) : EquivariantResidual (corrected τ s F A t) := by
  intro g
  rw [corrected,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : t ∈ cell τ (s i)
  · rw [indicator_of_mem h,map_sub,he g,ha i g]
  · rw [indicator_of_notMem h,map_zero]


theorem corrected_mean (ht : 0 < τ) (h : Spaced I s τ) (i : ↥I)
    (hi : CellIntegrable τ (s i) F) (ha : A i = cellMean hi + τ⁻¹ • J i) (φ : SpatialTest) :
    J i φ = -(∫ r in cell τ (s i), corrected τ s F A r φ) := by
  have hEq : (fun r => corrected τ s F A r φ) =ᵐ[volume.restrict (cell τ (s i))]
      (fun r => F r φ - A i φ) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
    dsimp only
    rw [corrected_on h i hr]
    rfl
  have hfin : Fact (volume (cell τ (s i)) < ⊤) := ⟨by simp [cell]⟩
  rw [integral_congr_ae hEq,integral_sub (hi φ) (integrable_const _),setIntegral_const,
    cell_volume ht.le,smul_eq_mul,ha,LinearMap.add_apply,cellMean_apply,LinearMap.smul_apply,
    smul_eq_mul]
  field_simp
  ring

theorem corrected_off_grid (τ : ℝ) (s : ι → ℝ) (F : ℝ → Residual) (A : ↥I → Residual) :
    ∀ᵐ r, (∀ j : ↥I, r ∉ cell τ (s j)) → corrected τ s F A r = 0 :=
  ae_of_all _ fun _ ht => corrected_off ht


end CriticalNS.Scheme

end Shard_CellCorrected

section Shard_CellGrid

/-! A single grid carries adjacent amplitudes, discrete selections, and half-open cell source averages simultaneously, with full margins at both ends. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse Radial
variable {B T t : ℝ} {j : ℤ}

@[expose] def timeCells (T : ℝ) := Finset.Ico (-⌈T⌉ - 2) (⌈T⌉ + 3)

theorem timeCells_eq (T : ℝ) : timeCells T = grid T := by
  ext i
  rw [timeCells,grid,Finset.mem_Ico,Finset.mem_Icc]
  omega

theorem timeCells_card (hT : 0 ≤ T) : ((timeCells T).card : ℝ) ≤ 2*T+7 := by
  rw [timeCells_eq]
  exact grid_card hT

private theorem timeCells_cover (hb : 0 < B) (ht : |t / τ B| ≤ T) :
    ∃ j : ↥(timeCells T), t ∈ cell (τ B) (midpoint B j) := by
  have h := τ_pos hb
  let i := ⌈t/τ B - 1/2⌉
  have hi : t/τ B - 1/2 ≤ i := Int.le_ceil _
  have hi' : (i:ℝ) < t/τ B - 1/2 + 1 := Int.ceil_lt_add_one _
  have hmem : i ∈ timeCells T := by
    rw [timeCells_eq]
    exact grid_buffer ht (abs_le.mpr (by constructor <;> linarith))
  refine ⟨⟨i,hmem⟩,?_⟩
  change τ B * (i:ℝ) - τ B/2 < t ∧ t ≤ τ B * (i:ℝ) + τ B/2
  constructor
  · linarith [(lt_div_iff₀ h).mp (show (i:ℝ)-1/2 < t/τ B by linarith)]
  · linarith [(div_le_iff₀ h).mp (show t/τ B ≤ (i:ℝ)+1/2 by linarith)]

theorem midpoint_spaced (hb : 0 < B) (I : Finset ℤ) :
    Spaced I (midpoint B) (τ B) := by
  rw [show midpoint B = (fun j : ℤ => (j:ℝ) * τ B) from funext fun _ => mul_comm _ _]
  exact spaced_integer (τ_pos hb).le I

theorem midpoint_mono (hb : 0 < B) : Monotone (midpoint B) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij : (i:ℝ) ≤ j) (τ_pos hb).le

@[expose] def gridEnd (B T : ℝ) := τ B * (T+4)

theorem timeCells_range (hb : 0 < B) (hj : j ∈ timeCells T) :
    midpoint B j ∈ Icc (-gridEnd B T) (gridEnd B T) ∧
    Ioc (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j)) ⊆
      Ioc (-gridEnd B T) (gridEnd B T) := by
  rw [timeCells_eq,grid,Finset.mem_Icc,← Int.cast_le (R := ℝ),← Int.cast_le (R := ℝ)] at hj
  push_cast at hj
  have h := τ_pos hb
  have hl := mul_le_mul_of_nonneg_left (show -(T+3) ≤ (j:ℝ) by
    linarith [Int.ceil_lt_add_one T]) h.le
  have hr := mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ T+3 by
    linarith [Int.ceil_lt_add_one T]) h.le
  unfold gridEnd midpoint lowerEdge upperEdge
  exact ⟨⟨by linarith,by linarith⟩,Ioc_subset_Ioc (by linarith) (by linarith)⟩

private theorem cell_distance (hb : 0 < B) (ht : t ∈ cell (τ B) (midpoint B j)) :
    |t/τ B - j| ≤ 1/2 := by
  unfold cell midpoint at ht
  have h := τ_pos hb
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith [ht.1,ht.2]


end CriticalNS.Scheme

end Shard_CellGrid

section Shard_CellWindow

/-! Cellwise support checks for the source: time averages use half-open cells, while activity and orbit windows use closed intervals. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse Radial
open scoped ENNReal NNReal
variable {B a c g t D : ℝ} {E : ℝ → ℝ} {K : ℝ≥0} {n : ℕ} {j : ℤ}
  {F : ℝ → Residual}

@[expose] def wide (B : ℝ) (j : ℤ) :=
  Icc (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j))

theorem midpoint_mem_wide (hb : 0 < B) (j : ℤ) : midpoint B j ∈ wide B j := by
  have ht := τ_pos hb
  unfold wide lowerEdge upperEdge
  exact ⟨by linarith,by linarith⟩

private theorem cell_subset_wide (hb : 0 < B) (j : ℤ) :
    cell (τ B) (midpoint B j) ⊆ wide B j :=
  (cell_sub_enlarged (τ_pos hb).le _).trans Ioc_subset_Icc_self

theorem wide_diam (j : ℤ) (s) (hs : s ∈ wide B j) (t) (ht : t ∈ wide B j) :
    |s-t| ≤ 4 * τ B / 3 := by
  unfold wide lowerEdge upperEdge at hs ht
  rw [abs_le]
  constructor <;> linarith [hs.1,ht.1,hs.2,ht.2]

private theorem wide_active (hb : 0 < B) (ha : 0 < a) (h : activeCell (energyAt E B a) j) :
    ∃ t ∈ wide B j, 2 < energyTime E B a t := by
  obtain ⟨s,hs,hs'⟩ := h
  have ht := τ_pos hb
  refine ⟨τ B * s,?_,by rwa [energyTime_eq E hb ha,mul_div_cancel_left₀ _ ht.ne']⟩
  unfold wide lowerEdge upperEdge midpoint
  obtain ⟨hl,hr⟩ := abs_le.mp hs
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl ht.le,mul_le_mul_of_nonneg_left hr ht.le]

private theorem wide_bounds (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < B) (ha : 0 < a)
    (hη : 6 * η B g ≤ 2) (hw : windowRate K B a g < zeta n/20)
    (h : activeCell (energyAt E B a) j) :
    (∀ s ∈ wide B j, 2 * η B g < energyTime E B a s) ∧
    ∀ s ∈ wide B j, ∀ t ∈ wide B j,
      |shellRadius E c B a s - shellRadius E c B a t| / shellRadius E c B a t < zeta n/10 := by
  obtain ⟨u,hu,hu'⟩ := wide_active hb ha h
  exact active_window he hK hc hb ha hw (fun s hs t ht =>
    (wide_diam (B := B) j s hs t ht).trans (by linarith [τ_pos hb])) ⟨u,hu,hη.trans hu'.le⟩

theorem layer_moving {R S i : ℝ} (hS : 0 < S) (hi : 0 ≤ i) (hi' : i ≤ 20)
    (hr : |R-S| / S < zeta n/10) :
    layer n R i < layer n S (i+3/40) := by
  have h := layer_range n zero_lt_one hi hi'
  rw [layer,mul_one] at h
  have hz := zeta_pos n
  have hu := (le_abs_self _).trans_lt ((div_lt_iff₀ hS).mp hr)
  have ht := mul_lt_mul_of_pos_left hu (show 0 < beta n + i*zeta n by linarith [h.1])
  have ht' := mul_lt_mul_of_pos_right h.2 (show 0 < zeta n/10*S by positivity)
  unfold layer
  linarith

theorem inactive_mean (hb : 0 < B) (ha : 0 < a)
    (hi : CellIntegrable (τ B) (midpoint B j) F)
    (hz : ∀ᵐ s, energyTime E B a s ≤ 2 → F s = 0)
    (h : ¬activeCell (energyAt E B a) j) : cellMean hi = 0 := by
  apply cellMean_zero
  filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem measurableSet_Ioc] with s hs hm
  apply hs
  rw [energyTime_eq E hb ha]
  exact le_of_not_gt fun he => h ⟨s/τ B,cell_distance hb hm,he⟩


/-! Equality on balls tested against all divergence-free fields, without imposing pointwise support on projected distributions. -/
@[expose] def LocalResidualAt (r : ℝ) (G : Residual) : Prop :=
  ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ r → φ.val x = ψ.val x) → G φ = G ψ

theorem LocalResidualAt.mono {r s : ℝ} {G : Residual} (h : LocalResidualAt r G) (hrs : r ≤ s) :
    LocalResidualAt s G :=
  fun φ ψ he => h φ ψ fun x hx => he x (hx.trans hrs)

private theorem mean_support (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < B) (ha : 0 < a) (hD : 0 < D)
    (hη : 6 * η B g ≤ 2) (hw : windowRate K B a g < zeta n/20)
    (hi : CellIntegrable (τ B) (midpoint B j) F)
    (hs : ∀ᵐ s, LocalResidualAt (beta n * shellRadius E c B a s / D) (F s))
    (h : activeCell (energyAt E B a) j) :
    let R := shellRadius E c B a (midpoint B j)
    2 * η B g < energyTime E B a (midpoint B j) ∧
      LocalResidualAt (layer n R 2 / D) (cellMean hi) := by
  obtain ⟨hl,hr⟩ := wide_bounds he hK hc hb ha hη hw h
  have hm := midpoint_mem_wide hb j
  have hp := shellRadius_pos he hc hb ha (hl _ hm).le
  refine ⟨hl _ hm,cellMean_agree hi ?_⟩
  filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem measurableSet_Ioc] with s hs' hmem
  apply hs'.mono
  apply div_le_div_of_nonneg_right _ hD.le
  rw [← layer_zero]
  exact (layer_moving hp le_rfl (by norm_num : (0:ℝ) ≤ 20)
    (hr s (cell_subset_wide hb j hmem) _ hm)).le.trans
      ((layer_strict n hp).monotone (by norm_num))


end CriticalNS.Scheme

end Shard_CellWindow

section Shard_ActualCellLaw

/-! A single probabilistic selection rule covers both active and empty cells; at radius zero only the empty primary option is used. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse Radial ChoiceSpace
open scoped ENNReal NNReal
variable {B a c g D R γ d₀ r P S : ℝ} {E : ℝ → ℝ} {K : ℝ≥0} {n k : ℕ} {j : ℤ}
    {F : ℝ → Residual}

private theorem anchor_blank {ι : Type} {p : Primary ι} (h : kind p = Sum.inl ()) : anchor p = 0 := by
  rcases p with ⟨⟩ | ⟨i,y⟩
  · rfl
  · cases h

private theorem blank_misfit (D γ d₀ t : ℝ) (k : ℕ) :
    cellMisfit (k := k) D γ d₀ t 0 (Measure.dirac blank) = 0 := by
  have h : meanResidual (Measure.dirac blank) (primarySource D γ 2 t (gridBand d₀ k))
      (primarySource_continuous D γ 2 t (gridBand d₀ k)) = 0 := by
    ext φ
    rw [mean_apply,integral_dirac' _ _ (primarySource_continuous D γ 2 t (gridBand d₀ k) φ
      ).stronglyMeasurable]
    rfl
  rw [cellMisfit,h,map_zero,smul_zero,add_zero]

private theorem blank_law (n k : ℕ) (D γ d₀ P S : ℝ) (hR : 0 ≤ R) :
    CellLaw n k D γ d₀ R 0 P S := by
  refine ⟨Measure.dirac blank,inferInstance,?_,fun _ => rfl,?_⟩
  · intro o ho
    rw [anchor_blank (blank_support ho),flatDist_self,mul_zero,layer]
    have h := (beta_mem n).1
    have hz := zeta_pos n
    exact mul_nonneg (by linarith) hR
  · intro t _
    dsimp only
    rw [blank_misfit]
    exact ⟨fun _ => map_zero _,by simp [forceNorm,dualSize],by simp [stressNorm,dualSize]⟩

private theorem actual_cell_law (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < B) (ha : 0 < a) (hD : 0 < D)
    (hη : 6 * η B g ≤ 2) (hw : windowRate K B a g < zeta n/20)
    (hi : CellIntegrable (τ B) (midpoint B j) F)
    (hs : ∀ᵐ s, LocalResidualAt (beta n * shellRadius E c B a s / D) (F s))
    (hz : ∀ᵐ s, energyTime E B a s ≤ 2 → F s = 0)
    (hr : 0 ≤ r) (hf : ∀ᵐ s, forceNorm (F s) ≤ ENNReal.ofReal r)
    (ht : ∀ᵐ s, stressNorm D (F s) ≤ ENNReal.ofReal r)
    (heq : ∀ᵐ s, EquivariantResidual (F s))
    (hpos : ∀ s, 2 * η B g < energyTime E B a s →
      ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
        stressNorm D G ≤ ENNReal.ofReal r →
        LocalResidualAt (layer n (shellRadius E c B a s) 2 / D) G →
        CellLaw n k D γ d₀ (shellRadius E c B a s) G P S) :
    CellLaw n k D γ d₀ (shellRadius E c B a (midpoint B j)) (cellMean hi) P S := by
  by_cases h : activeCell (energyAt E B a) j
  · obtain ⟨hp,hl⟩ := mean_support he hK hc hb ha hD hη hw hi hs h
    exact hpos _ hp _ (cellMean_equivariant hi (ae_restrict_of_ae heq))
      (cellMean_dual (τ_pos hb) hi hr (ae_restrict_of_ae hf))
      (cellMean_dual (τ_pos hb) hi hr (ae_restrict_of_ae ht)) hl
  · rw [inactive_mean hb ha hi hz h]
    exact blank_law n k D γ d₀ P S (shellRadius_nonneg hc.le hb ha E _)


end CriticalNS.Scheme

end Shard_ActualCellLaw

section Shard_LocalSource

/-! Old residual interface for the localization induction step, using only the true radius, the sum of the two dual norms from the paper, and the action of the distribution on divergence-free test fields. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse Radial ChoiceSpace
open scoped ENNReal NNReal

structure LocalSource (n : ℕ) (E : ℝ → ℝ) (c B a D r : ℝ) (F : ℝ → Residual) : Prop where
  measurable : ∀ φ, AEStronglyMeasurable (fun t => F t φ) volume
  bound : ∀ᵐ t, forceNorm (F t) + stressNorm D (F t) ≤ ENNReal.ofReal r
  equiv : ∀ᵐ t, EquivariantResidual (F t)
  localAt : ∀ᵐ t, LocalResidualAt (beta n * shellRadius E c B a t / D) (F t)
  quiet : ∀ᵐ t, energyTime E B a t ≤ 2 → F t = 0

variable {b a c g D r T d₀ P S : ℝ} {E : ℝ → ℝ} {K : ℝ≥0} {n k : ℕ}
    {F : ℝ → Residual}

theorem LocalSource.force (h : LocalSource n E c b a D r F) :
    ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r :=
  h.bound.mono fun _ ht => le_trans le_self_add ht

theorem LocalSource.stress (h : LocalSource n E c b a D r F) :
    ∀ᵐ t, stressNorm D (F t) ≤ ENNReal.ofReal r :=
  h.bound.mono fun _ ht => le_trans le_add_self ht

theorem LocalSource.integrable (h : LocalSource n E c b a D r F) (hr : 0 ≤ r) (j : ℤ) :
    CellIntegrable (τ b) (midpoint b j) F :=
  cell_integrable hr h.measurable h.force _ _

theorem LocalSource.off_grid (h : LocalSource n E c b a D r F)
    (hb : 0 < b) (ha : 0 < a) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) :
    ∀ᵐ t, (∀ j : ↥(timeCells (T/spacing b a)), t ∉ cell (τ b) (midpoint b j)) → F t = 0 := by
  filter_upwards [h.quiet] with t ht hout
  apply ht
  by_contra! hpos
  rw [energyTime_eq E hb ha,energyAt] at hpos
  have hn : E (spacing b a * (t / τ b)) ≠ 0 := fun he => by rw [he,zero_div] at hpos; linarith
  have hp := spacing_pos hb ha
  have hu := hT _ hn
  rw [abs_mul,abs_of_pos hp] at hu
  obtain ⟨j,hj⟩ := timeCells_cover hb (show |t / τ b| ≤ T / spacing b a from
    (le_div_iff₀ hp).mpr (by linarith))
  exact hout j hj

theorem LocalSource.cell_law (h : LocalSource n E c b a D r F) (hr : 0 ≤ r)
    (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D)
    (hη : 6 * η b g ≤ 2) (hw : windowRate K b a g < zeta n/20)
    (hpos : ∀ s, 2 * η b g < energyTime E b a s →
      ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
        stressNorm D G ≤ ENNReal.ofReal r →
        LocalResidualAt (layer n (shellRadius E c b a s) 2 / D) G →
        CellLaw n k D amplitudeFactor d₀ (shellRadius E c b a s) G P S) (j : ℤ) :
    CellLaw n k D amplitudeFactor d₀ (shellRadius E c b a (midpoint b j))
      (cellMean (h.integrable hr j)) P S :=
  actual_cell_law he hK hc hb ha hD hη hw _ h.localAt h.quiet hr h.force h.stress h.equiv hpos


end CriticalNS.Scheme

end Shard_LocalSource
