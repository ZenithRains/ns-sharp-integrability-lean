module

public import CriticalNS.Iteration.GridActive
public import CriticalNS.Iteration.GridWaveEnergy
public import CriticalNS.Iteration.GridWaveEquation
public import CriticalNS.Iteration.PulseModulation
public import CriticalNS.Iteration.ResidualSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 按实际轨道计算切换的力及应力代价。先保留各中心的精确位移，再使用统一安放界。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

open scoped ENNReal

variable {U h R : ℝ}

def switchWeight (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) (i : GridIndex J) :=
  impulseMass (gridRadius Q d b z i) (deriv (gridAmplitude Q d b m e G z i) t)

def switchRadius (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (i : GridIndex J) :=
  modulationRadius l (gridRadius Q d b z i) K (scaledWrap l (X i t))
    (scaledWrap l (gridCenter l⁻¹ Q d b m e G z i t))

def switchBudget (U : ℝ) := 24 * (2*π * (U + gridDerivative U))

theorem switchWeight_nonneg (hb : 0 < b) (hd : ∀ k, 0 < d k) (hi : i ∈ selectedOrbits z) :
    0 ≤ switchWeight Q d b m e G z t i := by
  have hr := gridRadius_pos hb hd Q hi
  unfold switchWeight impulseMass
  positivity

theorem switchWeight_total (hb : 0 < b) (hd : ∀ k, 0 < d k) (hU : 0 ≤ U)
    (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (t : ℝ) :
    24 * (∑ i ∈ openOrbits b z t, switchWeight Q d b m e G z t i) ≤ switchBudget U := by
  simp only [switchWeight,impulseMass,← Finset.mul_sum,switchBudget]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (gridDerivative_sum hb hd hU hL t) (by positivity)) (by norm_num)

theorem dualSize_copies {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : SpatialTest →ₗ[ℝ] E} {I : Finset (GridIndex J)}
    {f : ↥(copies I) → Residual} {W : GridIndex J → ℝ} (hW : ∀ i ∈ I, 0 ≤ W i)
    (h : ∀ p, dualSize T (f p) ≤ ENNReal.ofReal (W p.val.1)) :
    dualSize T (∑ p, f p) ≤ ENNReal.ofReal (24*(∑ i ∈ I, W i)) := by
  refine dualSize_sum_bound (K := fun p : ↥(copies I) => W p.val.1)
    (fun p _ => hW _ (copies_mem.mp p.property)) (fun p _ => h p) ?_
  have he : (∑ p : ↥(copies I), W p.val.1) = ∑ p ∈ copies I, W p.1 :=
    (copies I).sum_attach (fun p => W p.1)
  rw [he,copies,Finset.sum_product,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Finset.sum_const,Finset.card_univ,card_gamma,nsmul_eq_mul]
    norm_num

theorem gridCopy_modulation (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*(1+K.rOut) < 1/2)
    (hh : 0 < h) {p : GridCopy J} (hp : p ∈ copies (openOrbits b z t))
    (hu : SmoothSlice (gridCopySource l Q d b m e G z K X t p)) :
    let f := sliceResidual l⁻¹ hu -
      lowResidual hh (projectForce (gridPointSource l⁻¹ Q d b m e G z t p))
    let w := switchWeight Q d b m e G z t p.1
    let R := switchRadius l Q d b m e G z K X t p.1
    forceNorm f ≤ ENNReal.ofReal ((1+lowMass)*w) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal ((R + lowMoment*h*l⁻¹)*w) := by
  have hi := copies_mem.mp hp
  have hr := gridRadius_pos hb hd Q (mem_openOrbits.mp hi).1
  have H := profile_modulation (p := gridCopyPos l X t p) (A := deriv (gridAmplitude Q d b m e G z p.1) t)
    hl hr (hk _ hi) (gridCopyDir_norm z p) hh (gridCopyPos l (gridCenter l⁻¹ Q d b m e G z) t p) hu
  dsimp only [gridPointSource,switchRadius,switchWeight,modulationRadius,gridCopyPos] at H ⊢
  rw [flatDist_act] at H
  rw [inv_inv]
  exact H

theorem gridModulation_total (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*(1+K.rOut) < 1/2)
    (hh : 0 < h) (hS : ∀ p ∈ copies (openOrbits b z t),
      SmoothSlice (gridCopySource l Q d b m e G z K X t p)) :
    let f := gridModulation l Q d b m e G z K X t hh hS
    let w := switchWeight Q d b m e G z t
    let R := switchRadius l Q d b m e G z K X t
    forceNorm f ≤ ENNReal.ofReal (24*∑ i ∈ openOrbits b z t, (1+lowMass)*w i) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal
      (24*∑ i ∈ openOrbits b z t, (R i + lowMoment*h*l⁻¹)*w i) := by
  intro f w R
  have hw (i) (hi : i ∈ openOrbits b z t) : 0 ≤ w i :=
    switchWeight_nonneg hb hd (mem_openOrbits.mp hi).1
  have hR (i) (hi : i ∈ openOrbits b z t) : 0 ≤ R i :=
    modulationRadius_nonneg hl (gridRadius_pos hb hd Q (mem_openOrbits.mp hi).1) K _ _
  have H (p : ↥(copies (openOrbits b z t))) :=
    gridCopy_modulation hb hl hd hk hh p.property (hS p.val p.property)
  have hc := lowMoment_pos
  constructor
  · exact dualSize_copies (T := forceTest) (W := fun i => (1+lowMass)*w i)
      (fun i hi => mul_nonneg (add_nonneg zero_le_one lowMass_pos.le) (hw _ hi))
      (fun p => (H p).1)
  · exact dualSize_copies (T := stressTest l⁻¹) (W := fun i => (R i + lowMoment*h*l⁻¹)*w i)
      (fun i hi => mul_nonneg (add_nonneg (hR _ hi) (by positivity)) (hw _ hi))
      (fun p => (H p).2)

theorem gridModulation_bounds (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*(1+K.rOut) < 1/2)
    (hh : 0 < h) (hS : ∀ p ∈ copies (openOrbits b z t),
      SmoothSlice (gridCopySource l Q d b m e G z K X t p))
    (hU : 0 ≤ U) (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (hR : 0 ≤ R)
    (hs : ∀ i ∈ openOrbits b z t, switchRadius l Q d b m e G z K X t i ≤ R) :
    let f := gridModulation l Q d b m e G z K X t hh hS
    forceNorm f ≤ ENNReal.ofReal ((1+lowMass)*switchBudget U) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal ((R + lowMoment*h*l⁻¹)*switchBudget U) := by
  have he := switchWeight_total hb hd hU hL t
  obtain ⟨hf,hg⟩ := gridModulation_total hb hl hd hk hh hS
  have hp := lowMoment_pos
  intro f
  constructor
  · refine hf.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one lowMass_pos.le)
  · refine hg.trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ R + lowMoment*h*l⁻¹))
    rw [mul_left_comm _ 24,Finset.mul_sum (a := R+_)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (add_le_add (hs i hi) le_rfl)
        (switchWeight_nonneg hb hd (mem_openOrbits.mp hi).1)) (by norm_num)

theorem switchRadius_le (hl : 0 < l) (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (i : GridIndex J) :
    switchRadius l Q d b m e G z K X t i ≤ gridRadius Q d b z i * (1+K.rOut) +
      dist (gridCenter l⁻¹ Q d b m e G z i t) (X i t) := by
  unfold switchRadius modulationRadius
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (flatDist_scaledWrap_le hl _ _)
    (inv_pos.mpr hl).le).trans_eq (inv_mul_cancel_left₀ hl.ne' _))

theorem gridCenter_displacement {V : Velocity} {w : Vec} {M : ℝ}
    (hX : CenterMotion l (gridWindow b i) V (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (h₀ : X i (gridStart b i) = gridCenter l⁻¹ Q d b m e G z i (gridStart b i) + w)
    (hV : ∀ s ∈ gridWindow b i, ‖V s (scaledWrap l (X i s))‖ ≤ M)
    (ht : t ∈ gridWindow b i) :
    dist (gridCenter l⁻¹ Q d b m e G z i t) (X i t) ≤ ‖w‖ + 4 * τ b / 3 * M := by
  have hh := hX.drift_le (gridCenter_motion hA l⁻¹) h₀ hV ht
  have he : M * (gridStop b i - gridStart b i) = 4 * τ b / 3 * M := by
    unfold gridStart gridStop lowerEdge upperEdge
    ring
  rw [he] at hh
  exact (dist_triangle _ _ _).trans (add_le_add
    (le_of_eq (by rw [dist_comm,dist_eq_norm,add_sub_cancel_left])) hh)

theorem gridModulation_placement {ℓ : ℝ} (hb : 1 ≤ b) (hl : 0 < l)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hK : K.rOut ≤ 1)
    (hgap : 4*gridRadiusUpper Q ≤ b^(9/10-γ₂/3))
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*(1+K.rOut) < 1/2)
    (hℓ : b^(-γ₂) ≤ ℓ) (hh : 0 < ℓ/l⁻¹)
    (hS : ∀ p ∈ copies (openOrbits b z t),
      SmoothSlice (gridCopySource l Q d b m e G z K X t p))
    (hU : 0 ≤ U) (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1)))
    (hm : ∀ i ∈ openOrbits b z t,
      dist (gridCenter l⁻¹ Q d b m e G z i t) (X i t) ≤ ℓ + separation b) :
    let f := gridModulation l Q d b m e G z K X t hh hS
    forceNorm f ≤ ENNReal.ofReal ((1+lowMass)*switchBudget U) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal
      (((1+lowMoment)*ℓ + 3/2*separation b)*switchBudget U) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ i, 0 < d i := fun i => (Real.rpow_pos_of_pos hb' _).trans_le (hd i)
  have hs := separation_pos hb'
  have hℓ' := (Real.rpow_pos_of_pos hb' _).trans_le hℓ
  have hR : ∀ i ∈ openOrbits b z t,
      switchRadius l Q d b m e G z K X t i ≤ ℓ + 3/2*separation b := by
    intro i hi
    refine (switchRadius_le hl Q d b m e G z K X t i).trans ?_
    have hc := gridRadius_core hb hK γ₂_nonneg hd hgap
      (mem_openOrbits.mp hi).1
    linarith [hm i hi]
  have h := gridModulation_bounds hb' hl hd' hk hh hS hU hL (by positivity) hR
  rwa [show ℓ + 3/2*separation b + lowMoment*(ℓ/l⁻¹)*l⁻¹ =
    (1+lowMoment)*ℓ + 3/2*separation b by field_simp; ring] at h

theorem switchBudget_nonneg (hU : 0 ≤ U) : 0 ≤ switchBudget U :=
  mul_nonneg (by norm_num) (mul_nonneg (by positivity) (add_nonneg hU (hU.trans (le_max_right _ _))))

theorem gridModulation_price {ℓ : ℝ} (hb : 1 ≤ b) (hℓ : b^(-γ₂) ≤ ℓ) (hU : 0 ≤ U) :
    ((1+lowMoment)*ℓ + 3/2*separation b)*switchBudget U ≤
      (5/2+lowMoment)*switchBudget U * ℓ := by
  have hs : separation b ≤ ℓ :=
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith [γ₂_lt_one_fifteenth] : -(1 / 10 : ℝ) ≤ -γ₂)).trans hℓ
  rw [mul_right_comm (5/2+_)]
  exact mul_le_mul_of_nonneg_right (by linarith) (switchBudget_nonneg hU)

end CriticalNS.Scheme
