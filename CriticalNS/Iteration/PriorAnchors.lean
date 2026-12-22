module

public import CriticalNS.Correction.PositionTails
public import CriticalNS.Iteration.GridOrbits
public import CriticalNS.Iteration.GridViscosity
public import CriticalNS.Iteration.ResidualScales
public import CriticalNS.Iteration.WaveEquations
public import CriticalNS.Scales.Exponents
public import CriticalNS.Scales.Regimes
public import CriticalNS.Vortex.ImpulsePaths
public import CriticalNS.Vortex.OrbitGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saved Waves, Prior Time Windows, Orbit Anchors, and Prior Grid Interactions

Monograph chapter `CriticalNS.Iteration.PriorAnchors` consolidating 13 topological layer sections.
-/

public section
noncomputable section

section Shard_SavedWave

/-! Pulse data retained across steps. Each generation stores only the realized option, amplitude input, kernel, and center; subsequent energy, area, and velocity upper bounds are recovered from these data. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {Q b l t : ℝ}

structure SavedWave where
  cells : Finset ℤ
  k : ℕ
  d : Fin (k+1) → ℝ
  z : ↥cells → OptionSpace (Fin (k+1))
  m₀ : ℝ
  e : ℝ → ℝ
  G : ℝ → ℝ
  K : Hill.Kernel
  path : GridIndex cells → ℝ → Vec

namespace SavedWave

@[expose] def reps (w : SavedWave) := selectedOrbits w.z

@[expose] def radius (w : SavedWave) (Q b : ℝ) := gridRadius Q w.d b w.z

@[expose] def amp (w : SavedWave) (Q b : ℝ) := gridAmplitude Q w.d b w.m₀ w.e w.G w.z

@[expose] def wave (w : SavedWave) (Q b l : ℝ) :=
  gridWave l Q w.d b w.m₀ w.e w.G w.z w.K w.path

structure Valid (w : SavedWave) (Q b l : ℝ) : Prop where
  bands : ∀ i, 0 < w.d i
  gate : 0 < w.m₀
  gap : ∀ s, w.G s ≤ 10
  kernel : w.K.rOut ≤ 1
  rotation : ∀ g y, w.K.normed volume (rotate g y) = w.K.normed volume y
  small : ∀ i ∈ w.reps, l * w.radius Q b i ≤ 1/100
  continuous : ∀ i ∈ w.reps, Continuous (w.amp Q b i)
  speed : ∀ i ∈ w.reps,
    LipschitzOnWith ((gridHeight Q + 1) / τ b).toNNReal (w.path i) (gridWindow b i)

variable {w : SavedWave} {i : GridIndex w.cells}

private theorem Valid.radius_pos (h : w.Valid Q b l) (hb : 0 < b) (hi : i ∈ w.reps) :
    0 < w.radius Q b i := gridRadius_pos hb h.bands Q hi

theorem Valid.lower (h : w.Valid Q b l) (hb : 0 < b) (hi : i ∈ w.reps) :
    gridRadiusLower Q ≤ b * w.radius Q b i :=
  gridRadius_lower hb h.bands hi

theorem Valid.energy (h : w.Valid Q b l) (hb : 0 < b) (hi : i ∈ w.reps) (s : ℝ) :
    w.amp Q b i s ^ 2 * w.radius Q b i ^ 3 ≤ gridEnergy Q :=
  gridAmplitude_energy hb h.bands h.gate h.gap hi

theorem Valid.support (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (hi : i ∈ w.reps) :
    l * w.radius Q b i * w.K.rOut < 1/2 := by
  nlinarith [mul_pos hl (h.radius_pos hb hi),h.small i hi,h.kernel]

private theorem Valid.representative (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l)
    (hi : i ∈ w.reps) (s : ℝ) :
    Equivariant (pulseOrbit (periodVelocity (l*w.radius Q b i) w.K)
      (gridDir w.z i) (scaledWrap l (w.path i s)) (w.amp Q b i s)) :=
  pulseOrbit_equivariant (fun g => periodVelocity_push g (mul_pos hl (h.radius_pos hb hi))
    (h.support hb hl hi) (h.rotation g) _) _ _

theorem valid_of_motion {V : Velocity} (hb : 0 < b)
    (hd : ∀ k, 0 < w.d k) (hm : 0 < w.m₀) (hG : ∀ s, w.G s ≤ 10) (hK : w.K.rOut ≤ 1)
    (hrot : ∀ g y, w.K.normed volume (rotate g y) = w.K.normed volume y)
    (hs : ∀ i ∈ w.reps, l*w.radius Q b i ≤ 1/100)
    (hA : ∀ i ∈ w.reps, Continuous (w.amp Q b i))
    (hX : ∀ i ∈ w.reps, CenterMotion l (gridWindow b i) V
      (w.amp Q b i) (gridDir w.z i) (w.path i))
    (hV : ∀ t x, ‖V t x‖ ≤ b^(3/2:ℝ)) :
    w.Valid Q b l := by
  refine ⟨hd,hm,hG,hK,hrot,hs,hA,fun i hi => ?_⟩
  have he : (gridHeight Q+1)/τ b = gridHeight Q*b^(3/2:ℝ)+b^(3/2:ℝ) := by
    rw [τ_rpow hb, Real.rpow_neg hb.le,div_inv_eq_mul,add_mul,one_mul]
  rw [he]
  exact gridCenter_lip hb hd hm hG (hX i hi) (fun t _ => hV t _)

end SavedWave


end CriticalNS.Scheme

end Shard_SavedWave

section Shard_DampedPulseEndpoints

/-!
# Velocity and Gradient Endpoints for Saved Pulses

Sums run only over the at most 48 nonzero copies. The energy upper bound uses the self-energy of each profile directly,
independent of relative center positions and valid up to the closed-window endpoints.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme.SavedWave

open CriticalNS.Fourier Damped Chart Pulse Hill Rotations Scale MeasureTheory
open scoped Real

variable {w : SavedWave} {Q b l : ℝ}

@[expose] def peakCost (Q : ℝ) := 48 * (valueTailCost greenCost * gridHeight Q)
@[expose] def slopeCost (Q : ℝ) := 48 * (gradientTailCost greenCost * (gridHeight Q / gridRadiusLower Q))

theorem peakCost_pos (Q : ℝ) : 0 < peakCost Q :=
  mul_pos (by norm_num) (mul_pos value_cost_pos (gridHeight_pos Q))

theorem slopeCost_pos (Q : ℝ) : 0 < slopeCost Q :=
  mul_pos (by norm_num) (mul_pos gradient_cost_pos (div_pos (gridHeight_pos Q) (gridRadiusLower_pos Q)))

theorem Valid.top (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (t : ℝ) (x : Torus) :
    ‖w.wave Q b l t x‖ ≤ peakCost Q * b^(3/2:ℝ) ∧
    ‖spatialGradient l⁻¹ (w.wave Q b l t) x‖ ≤ slopeCost Q * b^(5/2:ℝ) := by
  simpa only [wave,peakCost,slopeCost,mul_assoc] using
    gridWave_top (z := w.z) (e := w.e) (X := w.path) (Q := Q) (t := t) hb hl h.bands h.kernel
      (fun i hi => h.small i (mem_openOrbits.mp (activeOrbits_subset hi)).1) h.gate h.gap x

theorem Valid.restored_top (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (t : ℝ) (x : Torus) :
    ‖restoreVelocity b l (w.wave Q b l) t x‖ ≤ peakCost Q * (b^2/l) := by
  rw [restoreVelocity,pullVelocity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (U_pos hb hl).le]
  refine (mul_le_mul_of_nonneg_left (h.top hb hl _ x).1 (U_pos hb hl).le).trans_eq ?_
  rw [mul_left_comm,← U_peak hb,τ_rpow hb,Real.rpow_neg hb.le,inv_inv]

theorem Valid.derivatives (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (t : ℝ) :
    (∫ x, ‖spatialGradient l⁻¹ (w.wave Q b l t) x‖ ∂boxVolume l) ≤
      48 * gridGradientCost Q * b^(-(1/2:ℝ)) ∧
    (∫ x, ‖physicalLaplace l⁻¹ (w.wave Q b l t) x‖ ∂boxVolume l) ≤
      48 * gridLaplaceCost Q * √b := by
  simpa only [wave,mul_assoc] using
    gridWave_derivatives (z := w.z) (e := w.e) (X := w.path) (Q := Q) (t := t) hb hl
      h.bands h.kernel (fun i hi => h.small i (mem_openOrbits.mp (activeOrbits_subset hi)).1)
      h.gate h.gap

theorem Valid.smooth (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (t : ℝ) :
    SmoothSlice (w.wave Q b l t) := by
  rw [wave,gridWave_active_sum hb]
  exact smoothSlice_sum _ fun p _ => gridCopy_active_smooth hb hl h.bands h.kernel
    (fun i hi => h.small i (mem_openOrbits.mp (activeOrbits_subset hi)).1) p


@[expose] def energyCost (Q : ℝ) :=
  gridEnergy Q * (CV + (smoothingEnergyCost + periodicEnergyCost greenCost * (1/100)^3))

private theorem energyCost_pos (Q : ℝ) : 0 < energyCost Q := by
  have h₁ := greenCost_nonneg 0
  have h₂ := smoothingEnergyCost_nonneg
  have h₃ := CV_pos
  have h₄ := gridEnergy_pos Q
  unfold energyCost periodicEnergyCost
  positivity

private theorem profile_self_bound {r A : ℝ} {K : Hill.Kernel} {ξ : Vec}
    (hl : 0 < l) (hr : 0 < r) (hsmall : l*r ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ gridEnergy Q) (y : Torus) :
    physicalEnergy l⁻¹ (A • profile l r K ξ y) ≤ energyCost Q := by
  have h₀ := K.rOut_pos
  have h₁ : 0 ≤ periodicEnergyCost greenCost := by
    have h := greenCost_nonneg 0
    unfold periodicEnergyCost
    positivity
  have h₂ := smoothingEnergyCost_nonneg
  have h₃ := CV_pos
  have h₄ := le_trans (le_abs_self _) (profile_energy hl hr hsmall hK hξ y A)
  rw [physicalEnergy,inv_inv]
  refine (sub_le_iff_le_add'.mp h₄).trans ?_
  rw [show CV * r^3 * A^2 = A^2 * r^3 * CV by ring,← mul_add]
  apply mul_le_mul hA _ (by positivity) (gridEnergy_pos Q).le
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_right h₂ (pow_le_one₀ h₀.le hK)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hl hr).le hsmall _) h₁

theorem Valid.energy_bound (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (t : ℝ) :
    √(physicalEnergy l⁻¹ (w.wave Q b l t)) ≤ 48 * √(energyCost Q) := by
  rw [wave,gridWave_active_sum hb]
  have hs := gridCopy_active_smooth (z := w.z) (m := w.m₀) (Q := Q) (e := w.e) (G := w.G)
    (X := w.path) (t := t) hb hl h.bands h.kernel
    (fun i hi => h.small i (mem_openOrbits.mp (activeOrbits_subset hi)).1)
  apply (physicalEnergy_sum (fun i => (hs i).continuous) _).trans
  refine (Finset.sum_le_card_nsmul _ _ (√(energyCost Q)) ?_).trans ?_
  · intro i _
    have hi := gridCopy_active_mem i.property
    exact Real.sqrt_le_sqrt (profile_self_bound hl (h.radius_pos hb hi) (h.small _ hi)
      h.kernel (gridCopyDir_norm _ _) (h.energy hb hi t) _)
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast activeCopies_card hb) (Real.sqrt_nonneg _)

end CriticalNS.Scheme.SavedWave

end Shard_DampedPulseEndpoints

section Shard_PriorWindow

/-! Exact length and center speed of prior full windows in the current time variable. Only the time parameter changes, while centers remain on the unit torus. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {Q b l t : ℝ}
variable {b₀ l₀ s : ℝ} {w : SavedWave} {i : GridIndex w.cells}

@[expose] def clockRatio (b₀ b l₀ l : ℝ) := timeUnit b l / timeUnit b₀ l₀

@[expose] def priorSpacing (b₀ b l₀ l : ℝ) := τ b₀ / clockRatio b₀ b l₀ l

@[expose] def tickWindow (T : ℝ) (j : ℤ) : Set ℝ := Icc (T*j-2*T/3) (T*j+2*T/3)

private theorem mem_tickWindow {T : ℝ} {j : ℤ} :
    t ∈ tickWindow T j ↔ |t - T*j| ≤ 2*T/3 := by
  rw [tickWindow,mem_Icc,abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

private theorem gridWindow_tick {J : Finset ℤ} (b : ℝ) (j : GridIndex J) :
    gridWindow b j = tickWindow (τ b) j.1.val := rfl

private theorem clockRatio_pos (hb₀ : 0 < b₀) (hb : 0 < b) (hl₀ : 0 < l₀) (hl : 0 < l) :
    0 < clockRatio b₀ b l₀ l := div_pos (timeUnit_pos hb hl) (timeUnit_pos hb₀ hl₀)

private theorem priorSpacing_exact (hb₀ : 0 < b₀) (hB : b₀ ≤ b) (hl : 0 < l) (hL : l ≤ l₀) :
    priorSpacing b₀ b l₀ l = τ b * (l₀/l*(b/b₀))^2 ∧ τ b ≤ priorSpacing b₀ b l₀ l := by
  obtain ⟨_,h,h',_⟩ := earlier_window hb₀ hB hl hL
  rw [priorSpacing,clockRatio,div_div_eq_mul_div]
  exact ⟨h,h'⟩

theorem priorWindow_iff {J : Finset ℤ} {j : GridIndex J}
    (hb₀ : 0 < b₀) (hb : 0 < b) (hl₀ : 0 < l₀) (hl : 0 < l) :
    t ∈ tickWindow (priorSpacing b₀ b l₀ l) j.1.val ↔
      clockRatio b₀ b l₀ l*t ∈ gridWindow b₀ j := by
  let c := clockRatio b₀ b l₀ l
  have hc : 0 < c := clockRatio_pos hb₀ hb hl₀ hl
  rw [gridWindow_tick,mem_tickWindow,mem_tickWindow,priorSpacing]
  change |t-τ b₀/c*j.1.val| ≤ 2*(τ b₀/c)/3 ↔ |c*t-τ b₀*j.1.val| ≤ _
  rw [← mul_le_mul_iff_right₀ hc,← abs_of_pos hc,← abs_mul,abs_of_pos hc,
    mul_sub,← mul_assoc c (τ b₀/c),mul_div_cancel₀ _ hc.ne']
  field_simp

@[expose] def SavedWave.position (w : SavedWave) (b₀ b l₀ l : ℝ) (i : GridIndex w.cells) (t : ℝ) :=
  scaledWrap l₀ (w.path i (clockRatio b₀ b l₀ l * t))

private theorem prior_speed_exact (hb₀ : 0 < b₀) (hB : b₀ ≤ b) (hl : 0 < l) (hL : l ≤ l₀) (C : ℝ) :
    l₀ * (C/τ b₀) * clockRatio b₀ b l₀ l =
      l * (C * ((b₀/b)^2/(l₀/l)/τ b)) := by
  have h := earlier_window hb₀ hB hl hL
  change l₀ * (C/τ b₀) * (timeUnit b l / timeUnit b₀ l₀) = _
  rw [← h.2.2.2.1,← h.1]
  field_simp


private theorem SavedWave.Valid.moving (h : w.Valid Q b₀ l₀) (hi : i ∈ w.reps)
    (hb₀ : 0 < b₀) (hB : b₀ ≤ b) (hl : 0 < l) (hL : l ≤ l₀) :
    TorusLipschitzOn l ((gridHeight Q+1)/τ b)
      (tickWindow (priorSpacing b₀ b l₀ l) i.1.val) (w.position b₀ b l₀ l i) := by
  have hb := hb₀.trans_le hB
  have hl₀ := hl.trans_le hL
  have hv := gridHeight_pos Q
  have hτ := τ_pos hb₀
  have hc := clockRatio_pos hb₀ hb hl₀ hl
  intro s hs t ht
  have hk := (h.speed i hi).dist_le_mul _ ((priorWindow_iff (j := i) hb₀ hb hl₀ hl).mp hs)
    _ ((priorWindow_iff (j := i) hb₀ hb hl₀ hl).mp ht)
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hc] at hk
  refine (flatDist_scaledWrap_le hl₀ _ _).trans
    ((mul_le_mul_of_nonneg_left hk hl₀.le).trans ?_)
  rw [← mul_assoc,← mul_assoc,prior_speed_exact hb₀ hB hl hL]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hl.le) (abs_nonneg _)
  have hs' := (earlier_window hb₀ hB hl hL).2.2.2
  rw [← hs'.1]
  exact (mul_le_mul_of_nonneg_left hs'.2 (by positivity)).trans_eq (by ring)


end CriticalNS.Scheme

end Shard_PriorWindow

section Shard_PriorWindows

/-! At most two representatives per layer and cell. Against the new window, count only intersecting prior full windows without pre-filtering by radius or amplitude. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

private theorem cell_multiplicity (I : Finset (GridIndex J)) (v : ℤ) :
    (I.filter (fun j => j.1.val = v)).card ≤ 2 := by
  classical
  rw [show 2 = (Finset.univ : Finset Bool).card by simp]
  apply Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _)
  intro i hi j hj hij
  exact Prod.ext (Subtype.ext ((Finset.mem_filter.mp hi).2.trans
    (Finset.mem_filter.mp hj).2.symm)) hij

private theorem grid_neighbors (I : Finset (GridIndex J)) (hb : 0 < b) {i} (hi : i ∈ I) :
    (neighbors I (gridWindow b) i).card ≤ 5 := by
  refine neighbors_card_le_five (fun j => j.1.val) (base := 0) (τ_pos hb)
    (cell_multiplicity I) ?_ hi
  intro j _ t ht
  rw [zero_add]
  exact mem_tickWindow.mp ht

namespace Prior

variable (w : Fin n → SavedWave)

abbrev Rep := Σ j : Fin n, GridIndex (w j).cells
abbrev Copy := Σ j : Fin n, GridCopy (w j).cells

@[expose] def all : Finset (Rep w) := Finset.univ.sigma (fun j => (w j).reps)

@[expose] def space (d g : ℝ) (N n j : ℕ) :=
  priorSpacing (pace.B N j) (pace.B N n) (pace.L d g N j) (pace.L d g N n)

@[expose] def centers (d g : ℝ) (N : ℕ) (j : Rep w) :=
  (w j.1).position (pace.B N j.1) (pace.B N n) (pace.L d g N j.1) (pace.L d g N n) j.2

@[expose] def start (d g : ℝ) (N : ℕ) (j : Rep w) :=
  space pace d g N n j.1 * j.2.1.val - 2*space pace d g N n j.1 / 3

@[expose] def stop (d g : ℝ) (N : ℕ) (j : Rep w) :=
  space pace d g N n j.1 * j.2.1.val + 2*space pace d g N n j.1 / 3

@[expose] def lower (d g : ℝ) (N : ℕ) (i : GridIndex J) (j : Rep w) :=
  max (gridStart (pace.B N n) i) (start pace w d g N j)

@[expose] def upper (d g : ℝ) (N : ℕ) (i : GridIndex J) (j : Rep w) :=
  min (gridStop (pace.B N n) i) (stop pace w d g N j)

@[expose] def meetings (d g : ℝ) (N : ℕ) (i : GridIndex J) :=
  (all w).filter (fun j => lower pace w d g N i j ≤ upper pace w d g N i j)

@[expose] def Valid (Q d g : ℝ) (N : ℕ) : Prop :=
  ∀ j, (w j).Valid Q (pace.B N j) (pace.L d g N j)

variable {w} {i : GridIndex J} {j : Rep w}

theorem mem_all : j ∈ all w ↔ j.2 ∈ (w j.1).reps := by simp [all]

private theorem space_ge (hd : 0 < d) (hg : 0 ≤ g) {j : ℕ} (hj : j ≤ n) :
    τ (pace.B N n) ≤ space pace d g N n j :=
  (priorSpacing_exact (pace.B_pos N j) (pace.B_monotone N hj) (pace.L_pos hd g N n)
    (pace.L_antitone hd hg N hj)).2

private theorem meeting_edges (hj : j ∈ meetings pace w d g N i) :
    lower pace w d g N i j ≤ upper pace w d g N i j := (Finset.mem_filter.mp hj).2

private theorem mem_meeting :
    t ∈ Icc (lower pace w d g N i j) (upper pace w d g N i j) ↔
      t ∈ gridWindow (pace.B N n) i ∧ t ∈ tickWindow (space pace d g N n j.1) j.2.1.val := by
  change t ∈ Icc (max _ (start pace w d g N j)) (min _ (stop pace w d g N j)) ↔
    _ ∧ t ∈ Icc (start pace w d g N j) (stop pace w d g N j)
  rw [← Icc_inter_Icc]
  rfl

theorem mem_meetings (hj : j ∈ all w) (hi : t ∈ gridWindow (pace.B N n) i)
    (ht : t ∈ tickWindow (space pace d g N n j.1) j.2.1.val) :
    j ∈ meetings pace w d g N i ∧ t ∈ Icc (lower pace w d g N i j) (upper pace w d g N i j) := by
  have hm := (mem_meeting (pace := pace) (j := j) (i := i)).mpr ⟨hi,ht⟩
  exact ⟨Finset.mem_filter.mpr ⟨hj,hm.1.trans hm.2⟩,hm⟩

end Prior


namespace Prior
variable {w : Fin n → SavedWave} {i : GridIndex J} {j : Rep w}

private theorem level_cell_card (A : Finset (Rep w)) (k : ℕ) (v : ℤ) :
    ((A.filter (fun j => j.1.val = k)).filter (fun j => j.2.1.val = v)).card ≤ 2 := by
  classical
  rw [show 2 = (Finset.univ : Finset Bool).card by simp]
  apply Finset.card_le_card_of_injOn (fun j => j.2.2) (fun _ _ => Finset.mem_univ _)
  rintro ⟨i,x,p⟩ hi ⟨j,y,q⟩ hj hij
  obtain ⟨hi',hx⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',hy⟩ := Finset.mem_filter.mp hj
  have he : i = j := Fin.ext ((Finset.mem_filter.mp hi').2.trans
    (Finset.mem_filter.mp hj').2.symm)
  subst j
  have : x = y := Subtype.ext (hx.trans hy.symm)
  subst y
  change p = q at hij
  rw [hij]

private theorem meetings_card (hd : 0 < d) (hg : 0 ≤ g) (w : Fin n → SavedWave) (N : ℕ)
    (i : GridIndex J) : (meetings pace w d g N i).card ≤ 6*n := by
  refine prior_neighbors_card_le (fun j => j.1.val) (fun j => j.2.1.val)
    (fun _ => 0) (space pace d g N n) (p := τ (pace.B N n)*i.1.val) (τ_pos (pace.B_pos N n))
    (fun k hk => space_ge (pace := pace) hd hg hk.le) (fun j _ => j.1.isLt)
    (fun k _ => level_cell_card _ k) ?_
  intro j hj
  obtain ⟨hn,ho⟩ := (mem_meeting pace).mp (left_mem_Icc.mpr (meeting_edges (pace := pace) hj))
  rw [zero_add]
  exact ⟨_,mem_tickWindow.mp hn,mem_tickWindow.mp ho⟩

private theorem Valid.moving {pace : Pace} (h : Valid pace w Q d g N) (hd : 0 < d) (hg : 0 ≤ g)
    (hj : j ∈ meetings pace w d g N i) :
    TorusLipschitzOn (pace.L d g N n) ((gridHeight Q+1)/τ (pace.B N n))
      (Icc (lower pace w d g N i j) (upper pace w d g N i j)) (centers pace w d g N j) := by
  have h' := (h j.1).moving (mem_all.mp (Finset.mem_filter.mp hj).1)
    (pace.B_pos N j.1) (pace.B_monotone N j.1.isLt.le) (pace.L_pos hd g N n)
    (pace.L_antitone hd hg N j.1.isLt.le)
  exact fun s hs t ht => h' s ((mem_meeting pace).mp hs).2 t ((mem_meeting pace).mp ht).2

end Prior


end CriticalNS.Scheme

end Shard_PriorWindows

section Shard_PriorPlacement

/-! Place new centers simultaneously against all prior representatives. Collision avoidance uses triple the separation distance, subtracting the two orbit drifts separately afterwards. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}
open Metric
namespace Prior
variable {w : Fin n → SavedWave} {I : Finset (GridIndex J)} {ℓ r : ℝ}

@[expose] def Cleared (w : Fin n → SavedWave) (d g : ℝ) (N : ℕ) (I : Finset (GridIndex J))
    (r : ℝ) (X : GridIndex J → ℝ → Vec) :=
  let l := pace.L d g N n
  FamilyApart I (meetings pace w d g N) (gridWindow (pace.B N n)) (lower pace w d g N) (upper pace w d g N)
    (l*r) (l*r) (fun i t => scaledWrap l (X i t)) (centers pace w d g N)

@[expose] def CanPlace (w : Fin n → SavedWave) (d g : ℝ) (N : ℕ)
    (I : Finset (GridIndex J)) (ℓ r : ℝ) (X : GridIndex J → ℝ → Vec) :=
  ∃ y : GridIndex J → Vec, (∀ i ∈ I, ‖y i‖ ≤ ℓ) ∧
    Cleared pace w d g N I r (fun i t => X i t + y i)


private theorem eventual_place (hd : 0 < d) (hg : 0 ≤ g) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ w : Fin n → SavedWave, Valid pace w Q d g N →
      ∀ {J : Finset ℤ} (I : Finset (GridIndex J)) (ℓ : ℝ) (X : GridIndex J → ℝ → Vec),
      let l := pace.L d g N n
      let b := pace.B N n
      let T := gridWindow (J := J) b
      b^(-γ₂) ≤ ℓ → l * ℓ < 1/2 →
      (∀ i ∈ I, StraightOn (X i) (T i)) →
      (∀ i ∈ I, ∀ t ∈ T i, l * (‖X i t‖ + ℓ) ≤ 1/4) →
      (∀ i ∈ I, ∀ s ∈ T i, ∀ t ∈ T i, dist (X i s) (X i t) ≤ gridHeight Q/τ b * |s-t|) →
      CanPlace pace w d g N I ℓ (3*separation b) X := by
  obtain ⟨C,hC,hplace⟩ := exists_family_placement.{0,0}
  have hQ := gridHeight_pos Q
  have hH : 0 ≤ 2*gridHeight Q + 1 := by positivity
  filter_upwards [window_cost_small (pace := pace) hC.le hH] with N hcost
  intro n w hw J I ℓ X l b T hℓ hs hline hpos hvel
  have hb : 0 < b := pace.B_pos N n
  have hl : 0 < l := pace.L_pos hd g N n
  have hp := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  have hτ := τ_pos hb
  have hr := mul_pos (by norm_num : (0:ℝ)<3) (separation_pos hb)
  have hpath (i : GridIndex J) (j) (_ : j ∈ meetings pace w d g N i)
      (s : ℝ) (hs : s ∈ Icc (lower pace w d g N i j) (upper pace w d g N i j)) :
      s ∈ T i := ((mem_meeting pace).mp hs).1
  have hspeed : 0 ≤ gridHeight Q/τ b + (gridHeight Q+1)/τ b := by positivity
  have hspeed' : (gridHeight Q/τ b + (gridHeight Q+1)/τ b)*τ b ≤ 2*gridHeight Q+1 :=
    le_of_eq (by field_simp; ring)
  obtain ⟨y,hy,hY⟩ := hplace I (meetings pace w d g N) T X (centers pace w d g N)
    (lower pace w d g N) (upper pace w d g N) (fun _ _ => gridHeight Q/τ b)
    (fun _ _ => (gridHeight Q+1)/τ b) l ℓ _ _ hl hp hs hr hr hline hpos
    (fun _ _ _ hj => meeting_edges (pace := pace) hj) (fun _ _ _ _ => hspeed)
    (fun i hi j hj s hs t ht => hvel i hi _ (hpath i j hj s hs) _ (hpath i j hj t ht))
    (fun _ _ _ hj => hw.moving hd hg hj)
    (fun i hi => (placementCost_le_windows (p := τ b*i.1.val)
      hp.le hr.le hr.le hH (grid_neighbors I hb hi) (meetings_card (pace := pace) hd hg w N i)
      (fun _ hj => meeting_edges (pace := pace) hj)
      (fun j hj s hs => mem_tickWindow.mp (hpath i j hj s hs))
      (fun _ _ => hspeed) (fun _ _ => hspeed')).trans_lt (hcost n ℓ hℓ))
  exact ⟨y,fun i hi => by simpa using hy i hi,hY⟩

end Prior


end CriticalNS.Scheme

end Shard_PriorPlacement

section Shard_PriorAnchor

/-! Ideal straight-line paths for the realized grid. Even when a cell has zero energy, the Euclidean lift used during selection is controlled by the realized anchor and full-window displacement. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}
variable {ι : Type} {z : ↥J → OptionSpace ι} {e G E : ℝ → ℝ}
    {D a c ℓ M : ℝ} {u : ι → ℝ} {V : Velocity} {w : Fin n → SavedWave}

private theorem length_domain (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    pace.L d g N n ≤ d / pace.B N n := by
  apply div_le_div_of_nonneg_right _ (pace.B_pos N n).le
  exact (pace.δ_antitone hd hg N (Nat.zero_le n)).trans_eq (pace.δ_zero d g N)

private theorem eventual_length (hd : 0 < d) (hg : 0 ≤ g) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, pace.L d g N n * C < ε := by
  filter_upwards [pace.eventually_B (eventually_gt_atTop (d*C/ε))] with N hN
  intro n
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (length_domain (pace := pace) hd hg N n) hC.le) ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ (pace.B_pos N n)]
  exact (div_lt_iff₀' hε).mp (hN n)

theorem anchor_bound (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (he : b*l = a) (hl : 0 < l)
    (hbase : ∀ j : ↥J, (1/l) * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7) (j : ↥J) :
    l * (l⁻¹ * flatDist (anchor (z j).1) 0) ≤ 1/40 := by
  have hb' := hbase j
  rw [one_div] at hb'
  have hl' : layer n (shellRadius E c b a (midpoint b j)) 7 ≤
      shellRadius E c b a (midpoint b j) := by
    rcases (shellRadius_nonneg hc.le hb ha E (midpoint b j)).eq_or_lt with he'|hr
    · rw [← he']
      simp [layer]
    linarith [(layer_range n hr (by norm_num : (0:ℝ) ≤ 7) (by norm_num)).2]
  refine (mul_le_mul_of_nonneg_left (hb'.trans hl') hl.le).trans ?_
  subst a
  refine (mul_le_mul_of_nonneg_left ?_ hl.le).trans_eq
    (show l * (b/(b*l)/40) = 1/40 by field_simp)
  exact (shellRadius_upper hE hc hsmall hb ha _).le

private theorem grid_ideal_position (hb : 0 < b) (hl : 0 < l) (hu : ∀ k, 0 < u k)
    (hm : 0 < M) (hG : ∀ s, G s ≤ 10)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q u b M e G z i) (gridWindow b i))
    (hbase : ∀ j : ↥J, l * (l⁻¹ * flatDist (anchor (z j).1) 0) ≤ 1/40)
    (hℓ : ℓ ≤ 2) (hsmall : l*(4*gridHeight Q/3+2) < 1/5) (i : GridIndex J)
    (ht : t ∈ gridWindow b i) :
    l * (‖gridCenter l⁻¹ Q u b M e G z i t‖ + ℓ) ≤ 1/4 := by
  have h := gridCenter_norm (inv_pos.mpr hl) hb hu hm hG (hA i) ht
  have hm' := mul_le_mul_of_nonneg_left (add_le_add h hℓ) hl.le
  linarith [hbase i.1]


theorem eventual_ideal_grid (hd : 0 < d) (hg : 0 ≤ g) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ w : Fin n → SavedWave, Prior.Valid pace w Q d g N →
      ∀ {ι : Type} {J : Finset ℤ} (z : ↥J → OptionSpace ι) {u : ι → ℝ} {M ℓ : ℝ}
        {e G : ℝ → ℝ},
      let l := pace.L d g N n
      let b := pace.B N n
      (∀ k, 0 < u k) → 0 < M → (∀ s, G s ≤ 10) →
      (∀ i, ContinuousOn (gridAmplitude Q u b M e G z i) (gridWindow b i)) →
      (∀ j : ↥J, l * (l⁻¹ * flatDist (anchor (z j).1) 0) ≤ 1/40) →
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ →
      Prior.CanPlace pace w d g N (selectedOrbits z) ℓ (3*separation b)
        (gridCenter l⁻¹ Q u b M e G z) := by
  have hQ := gridHeight_pos Q
  filter_upwards [Prior.eventual_place (pace := pace) hd hg Q,
    eventual_length (pace := pace) hd hg (show 0 < 4*gridHeight Q/3+2 by positivity)
      (by norm_num : (0:ℝ) < 1/5)] with N hP hL
  intro n w hw ι J z u M ℓ e G l b hu hm hG hA hbase hℓ hℓ'
  have hl : 0 < l := pace.L_pos hd g N n
  have hb : 0 < b := pace.B_pos N n
  have hr : ℓ ≤ 2 := by
    have h : η b γ₂ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (pace.B_ge_one N n)
      (neg_nonpos.mpr γ₂_nonneg)
    linarith
  have hs : l * ℓ < 1/2 := by
    have h : l * (4*gridHeight Q/3+2) < 1/5 := hL n
    nlinarith
  refine hP n w hw _ _ _ hℓ hs (fun i _ => (gridCenter_motion (hA i) _).straightOn)
    (fun i _ _ ht => grid_ideal_position hb hl hu hm hG hA hbase hr (hL n) i ht) ?_
  intro i _
  refine (gridCenter_motion (hA i) l⁻¹).speed_bound ?_
  intro t _
  rw [gridDir_norm,mul_one]
  exact gridAmplitude_height hb hu hm hG


end CriticalNS.Scheme

end Shard_PriorAnchor

section Shard_PriorGridScale

/-! Amplitudes, radii, and logarithms of prior grids in current units. Ratios Bᵢ/Bₙ are kept between prior layers, and copy counts include only orbits active at the same instant. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b β l l₀ M t d : ℝ} {e G : ℝ → ℝ} {w : ι → ℝ}
    {p : GridCopy J} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}
    {N n i : ℕ}

@[expose] def priorPulseFactor (Q : ℝ) := √(gridEnergy Q / gridRadiusLower Q)

private theorem priorPulseFactor_pos (Q : ℝ) : 0 < priorPulseFactor Q :=
  Real.sqrt_pos.mpr (div_pos (gridEnergy_pos Q) (gridRadiusLower_pos Q))

private theorem prior_radius_unit (hl : 0 < l) (l₀ r : ℝ) : l * (l₀/l*r) = l₀*r := by
  field_simp

private theorem prior_profile (hl : 0 < l) (l₀ r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y : Torus) :
    profile l (l₀/l*r) K ξ y = profile l₀ r K ξ y := by
  unfold profile
  rw [prior_radius_unit hl]

private theorem prior_gridWave (hl : 0 < l) (hb : 0 < b) (α : ℝ) :
    α • gridWave l₀ Q w b M e G z K X t =
      ∑ p ∈ copies (activeOrbits Q w b M e G z t),
        (α * gridAmplitude Q w b M e G z p.1 t) •
          profile l (l₀/l*gridRadius Q w b z p.1) K (gridCopyDir z p) (gridCopyPos l₀ X t p) := by
  rw [gridWave_active hb,Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [smul_smul,prior_profile hl]

private theorem prior_amplitude_bound {r a : ℝ}
    (hl : 0 < l) (hl₀ : 0 < l₀) (hb : 0 < b) (hβ : 0 < β)
    (hr : 0 < r) (hc : gridRadiusLower Q ≤ b*r) (he : a^2*r^3 ≤ gridEnergy Q) :
    |U b l₀ / U β l * a| * (l₀/l*r) ≤ priorPulseFactor Q * (b/β) * √β :=
  (earlier_amplitude hr (gridRadiusLower_pos Q) hb hβ hl₀ hl hc he).2.2

private theorem prior_profileLog_bound {r : ℝ}
    (hl : 0 < l) (hl₀ : 0 < l₀)
    (hr : 0 < r) (hc : gridRadiusLower Q ≤ b*r) (hs : l₀*r ≤ 1/100) :
    profileLog (l*(l₀/l*r)) ≤ gridProfileLog l₀ b Q := by
  rw [prior_radius_unit hl]
  have h := mul_pos hl₀ hr
  refine (profileLog_le h (by linarith)).trans
    (add_le_add le_rfl ((Real.log_le_log (one_div_pos.mpr h) ?_).trans (le_max_right _ _)))
  rw [div_le_div_iff₀ h (mul_pos hl₀ (gridRadiusLower_pos Q)),one_mul,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left hc hl₀.le

private theorem prior_gridCopy (hl : 0 < l) (hl₀ : 0 < l₀) (hb : 0 < b) (hβ : 0 < β)
    (hw : ∀ k, 0 < w k) (hM : 0 < M) (hG : ∀ s, G s ≤ 10)
    (hp : p ∈ copies (activeOrbits Q w b M e G z t))
    (hs : l₀ * gridRadius Q w b z p.1 ≤ 1/100) :
    let s := l₀/l * gridRadius Q w b z p.1
    let a := U b l₀ / U β l * gridAmplitude Q w b M e G z p.1 t
    0 < s ∧ l*s ≤ 1/100 ∧ ‖gridCopyDir z p‖ = 1 ∧
      |a| * s ≤ priorPulseFactor Q * (b/β) * √β ∧
      profileLog (l*s) ≤ gridProfileLog l₀ b Q := by
  have hi := gridCopy_active_mem hp
  have hr := gridRadius_pos hb hw Q hi
  have hc := gridRadius_lower (Q := Q) hb hw hi
  exact ⟨mul_pos (div_pos hl₀ hl) hr,by rw [prior_radius_unit hl]; exact hs,gridCopyDir_norm z p,
    prior_amplitude_bound hl hl₀ hb hβ hr hc (gridAmplitude_energy hb hw hM hG hi),
    prior_profileLog_bound hl hl₀ hr hc hs⟩

private theorem prior_gridProfileLog (hN : 2 ≤ N) (hd : 0 < d) (hi : i ≤ n) (Q : ℝ) :
    gridProfileLog (pace.L d γ₁ N i) (pace.B N i) Q ≤ gridProfileLogBase d γ₁ Q * m N n ^ 4 := by
  refine (pace.gridProfileLog_scale hd γ₁_pos.le (adv_m_ge_one hN i) Q).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (m_nonneg N i)
    (add_le_add_right (Nat.cast_le.mpr hi) _) 4) (gridProfileLogBase_pos d Q γ₁_pos.le).le

variable {κ : Type*} {I : Finset κ} {level : κ → Fin n}

private theorem prior_grid_weighted {H : ℕ → ℝ} (hH : ∀ i, 0 ≤ H i)
    (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48) (N : ℕ) :
    (∑ j ∈ I, H (level j) * (pace.B N (level j) / pace.B N n)) ≤
      48 * ∑ i ∈ Finset.range n, H i * (pace.B N i / pace.B N n) := by
  rw [← Finset.sum_fiberwise' I level (fun i => H i * (pace.B N i / pace.B N n)),
    ← Fin.sum_univ_eq_sum_range (fun i => H i * (pace.B N i / pace.B N n)), Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI i)
    (mul_nonneg (hH i) (div_pos (pace.B_pos N i) (pace.B_pos N n)).le)

private theorem prior_grid_weight_precise
    (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48) (Q : ℝ) (N : ℕ) :
    (∑ j ∈ I, priorPulseFactor Q * (pace.B N (level j) / pace.B N n)) ≤
      48 * priorPulseFactor Q * (1 - pace.B N 0 / pace.B N n) := by
  refine (prior_grid_weighted (pace := pace) (H := fun _ => priorPulseFactor Q)
    (fun _ => (priorPulseFactor_pos Q).le) hI N).trans ?_
  rw [← Finset.mul_sum, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pace.earlier_ratio_precise N n)
    (mul_nonneg (by norm_num) (priorPulseFactor_pos Q).le)

private theorem prior_grid_weight
    (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48) (Q : ℝ) (N : ℕ) :
    (∑ j ∈ I, priorPulseFactor Q * (pace.B N (level j) / pace.B N n)) ≤ 48 * priorPulseFactor Q :=
  (prior_grid_weight_precise (pace := pace) hI Q N).trans (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (priorPulseFactor_pos Q).le)
    (sub_le_self _ (div_pos (pace.B_pos N 0) (pace.B_pos N n)).le))

private theorem prior_grid_weighted_succ {k : ℕ} {stepIndex : κ → Fin (k+1)}
    {H : ℕ → ℝ} (hH : ∀ i, 0 ≤ H i) (hm : Monotone H)
    (hI : ∀ i : Fin (k+1), (I.filter (fun j => stepIndex j = i)).card ≤ 48) (N : ℕ) :
    (∑ j ∈ I, H (stepIndex j) * (pace.B N (stepIndex j) / pace.B N (k+1))) ≤
      48 * (H k * ((2 * pace.B N k - pace.B N 0) / pace.B N (k+1))) := by
  refine (prior_grid_weighted (pace := pace) hH hI N).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [show (2:ℝ)-1 = 1 by norm_num, one_mul] using weighted_earlier (pace.B_pos N) hH hm (by norm_num) (pace.B_pos N (k+1))
    (pace.B_double N) k

private theorem prior_grid_subfamily {I' : Finset κ} (h : I' ⊆ I)
    (hI : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48) (Q : ℝ) (N : ℕ) :
    (∑ j ∈ I', priorPulseFactor Q * (pace.B N (level j) / pace.B N n)) ≤ 48 * priorPulseFactor Q :=
  prior_grid_weight (pace := pace) (fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter (fun j => level j = i) h)).trans (hI i)) Q N

end CriticalNS.Scheme

end Shard_PriorGridScale

section Shard_PriorCenters

/-! Solve the center equations after simultaneous placement. Drift is controlled by the prior-field velocity, while spatial gradients are used only for existence and uniqueness. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}
variable {ι : Type} {z : ↥J → OptionSpace ι} {e G E : ℝ → ℝ}
    {D a c ℓ M : ℝ} {u : ι → ℝ} {V : Velocity} {w : Fin n → SavedWave}

private theorem lift_gradient_lipschitz {v : Slice} {C : ℝ} (hl : 0 < l) (hs : SmoothSlice v)
    (h : ∀ x, ‖spatialGradient (1/l) v x‖ ≤ C) :
    LipschitzWith (((1/l)*C).toNNReal * l.toNNReal) (fun x => v (scaledWrap l x)) := by
  refine Rotations.scaled_lipschitz hl ?_
  intro p q
  have hC := (norm_nonneg _).trans (h 0)
  rw [Real.coe_toNNReal _ (by positivity),dist_comm,dist_eq_norm]
  exact gradient_lipschitz (one_div_pos.mpr hl) hs h p q

@[expose] def Prior.Motion (w : Fin n → SavedWave) (d g : ℝ) (N : ℕ)
    (Q : ℝ) (u : ι → ℝ) (M : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (V : Velocity) (ℓ : ℝ) (X : GridIndex J → ℝ → Vec) :=
  let b := pace.B N n
  let l := pace.L d g N n
  ∃ y : GridIndex J → Vec, (∀ i ∈ selectedOrbits z, ‖y i‖ ≤ ℓ) ∧
    (∀ i ∈ selectedOrbits z,
      X i (gridStart b i) = gridCenter l⁻¹ Q u b M e G z i (gridStart b i) + y i ∧
      CenterMotion l (gridWindow b i) V (gridAmplitude Q u b M e G z i) (gridDir z i) (X i)) ∧
    Prior.Cleared pace w d g N (selectedOrbits z) (separation b) X

namespace Prior

variable {X : GridIndex J → ℝ → Vec} {F H : ℝ}

theorem CanPlace.flow {pace : Pace} (hd : 0 < d)
    (h : CanPlace pace w d g N (selectedOrbits z) ℓ (3*separation (pace.B N n))
      (gridCenter (pace.L d g N n)⁻¹ Q u (pace.B N n) M e G z))
    (hA : ∀ i, ContinuousOn (gridAmplitude Q u (pace.B N n) M e G z i) (gridWindow (pace.B N n) i))
    (hV : ∀ p, Continuous (fun t => V t p)) (hs : ∀ t, SmoothSlice (V t))
    (hF : ∀ t x, ‖V t x‖ ≤ F)
    (hH : ∀ t x, ‖spatialGradient (1/pace.L d g N n) (V t) x‖ ≤ H)
    (herr : 4*τ (pace.B N n)/3*F ≤ separation (pace.B N n)) :
    ∃ X, Motion pace w d g N Q u M e G z V ℓ X := by
  let b := pace.B N n
  let l := pace.L d g N n
  have hb : 0 < b := pace.B_pos N n
  have hl : 0 < l := pace.L_pos hd g N n
  have hp := separation_pos hb
  obtain ⟨y,hy,hclear⟩ := h
  unfold Cleared at hclear
  dsimp only at hclear
  obtain ⟨X,hX,ha⟩ := FamilyApart.exists_centers (V := V)
    (X₀ := gridCenter l⁻¹ Q u b M e G z) (y := y) (a := gridStart b) (b := gridStop b)
    (A := gridAmplitude Q u b M e G z) (ξ := gridDir z)
    (M := fun _ => F) (K := fun _ => ((1/l)*H).toNNReal * l.toNNReal)
    (Dnew := 3*separation b) (Dold := 3*separation b)
    (dnew := separation b) (dold := separation b) (e := separation b)
    hclear hl (fun i _ => gridEdge_order hb i)
    (fun _ _ _ _ _ ht => ((mem_meeting pace).mp ht).1)
    (fun i _ => gridCenter_motion (hA i) l⁻¹) (fun i _ => hA i)
    (fun _ _ p => (hV p).continuousOn) (fun _ _ t _ => hF t)
    (fun _ _ t _ => lift_gradient_lipschitz hl (hs t) (hH t))
    (fun i _ => by unfold gridStop gridStart lowerEdge upperEdge; unfold b; linarith)
    (by linarith) (by linarith)
  exact ⟨X,y,hy,hX,ha⟩

theorem Motion.separated {pace : Pace} (h : Motion pace w d g N Q u M e G z V ℓ X) (t : ℝ) :
    GridSeparated (pace.L d g N n) (pace.B N n) z X t := by
  obtain ⟨_,_,_,hc⟩ := h
  exact gridSeparated_of_placement hc t

theorem Motion.displacement {pace : Pace} (h : Motion pace w d g N Q u M e G z V ℓ X)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q u (pace.B N n) M e G z i) (gridWindow (pace.B N n) i))
    (hF : ∀ t x, ‖V t x‖ ≤ F) {i : GridIndex J} (hi : i ∈ openOrbits (pace.B N n) z t) :
    dist (gridCenter (1/pace.L d g N n) Q u (pace.B N n) M e G z i t) (X i t) ≤
      ℓ + 4*τ (pace.B N n)/3*F := by
  obtain ⟨y,hy,hX,_⟩ := h
  obtain ⟨hi',ht⟩ := mem_openOrbits.mp hi
  obtain ⟨h₀,hx⟩ := hX i hi'
  rw [one_div]
  exact (gridCenter_displacement hx (hA i) h₀ (fun t _ => hF t _) ht).trans
    (add_le_add_left (hy i hi') _)

end Prior


end CriticalNS.Scheme

end Shard_PriorCenters

section Shard_PriorGridInteraction

/-! Prior small kernels used simultaneously for local energy and mixed stress. Their positions enter solely through separation from new orbits. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {N n : ℕ} {d Q F H R : ℝ} {κ : Type} {I : Finset κ}
    {level : κ → Fin n} {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec}
    {Y : κ → Torus} {u y : Slice}

/-! A prior small kernel at a given instant. Retains the realized logarithm of its source layer, with position supplied at the point of use. -/
structure PriorSmallAt (d Q : ℝ) (N n : ℕ) (I : Finset κ) (level : κ → Fin n)
    (r A : κ → ℝ) (K : κ → Hill.Kernel) (ξ : κ → Vec) : Prop where
  count : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48
  radius : ∀ j ∈ I, 0 < r j ∧ pace.L d γ₁ N n*r j ≤ 1/100 ∧ r j ≤ pace.B N n^(-(9/20:ℝ))
  kernel : ∀ j ∈ I, (K j).rOut ≤ 1
  direction : ∀ j ∈ I, ‖ξ j‖ = 1
  amplitude : ∀ j ∈ I, |A j| * r j ≤ priorPulseFactor Q * (pace.B N (level j)/pace.B N n) * √(pace.B N n)
  log : ∀ j ∈ I, profileLog (pace.L d γ₁ N n * r j) ≤
    gridProfileLog (pace.L d γ₁ N (level j)) (pace.B N (level j)) Q

private theorem PriorSmallAt.of_rescaled {pace : Pace} {s a : κ → ℝ} (hd : 0 < d)
    (hc : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48)
    (hs : ∀ j ∈ I, 0 < s j ∧ pace.L d γ₁ N (level j)*s j ≤ 1/100)
    (hr : ∀ j ∈ I, gridRadiusLower Q ≤ pace.B N (level j)*s j)
    (he : ∀ j ∈ I, a j^2*s j^3 ≤ gridEnergy Q)
    (hk : ∀ j ∈ I, (K j).rOut ≤ 1) (hξ : ∀ j ∈ I, ‖ξ j‖ = 1)
    (ht : ∀ j ∈ I, pace.L d γ₁ N (level j)/pace.L d γ₁ N n*s j ≤ pace.B N n^(-(9/20:ℝ))) :
    PriorSmallAt pace d Q N n I level (fun j => pace.L d γ₁ N (level j)/pace.L d γ₁ N n*s j)
      (fun j => U (pace.B N (level j)) (pace.L d γ₁ N (level j)) /
        U (pace.B N n) (pace.L d γ₁ N n) * a j) K ξ := by
  have hl := pace.L_pos hd γ₁ N n
  refine ⟨hc,?_,hk,hξ,?_,?_⟩
  · intro j hj
    exact ⟨mul_pos (div_pos (pace.L_pos hd γ₁ N _) hl) (hs j hj).1,
      by rw [prior_radius_unit hl]; exact (hs j hj).2,ht j hj⟩
  · exact fun j hj => prior_amplitude_bound hl (pace.L_pos hd γ₁ N _) (pace.B_pos N _) (pace.B_pos N _)
      (hs j hj).1 (hr j hj) (he j hj)
  · exact fun j hj => prior_profileLog_bound hl (pace.L_pos hd γ₁ N _) (hs j hj).1
      (hr j hj) (hs j hj).2

theorem PriorSmallAt.smooth {pace : Pace} (h : PriorSmallAt pace d Q N n I level r A K ξ) (hd : 0 < d)
    (Y : κ → Torus) :
    SmoothSlice (∑ j ∈ I, A j • profile (pace.L d γ₁ N n) (r j) (K j) (ξ j) (Y j)) :=
  smoothSlice_sum I (smooth_wave_family (pace.L_pos hd γ₁ N n)
    (fun j hj => (h.radius j hj).1) (fun j hj => (h.radius j hj).2.1) h.kernel ξ Y)

theorem PriorSmallAt.solenoidal {pace : Pace} (h : PriorSmallAt pace d Q N n I level r A K ξ) (hd : 0 < d)
    (Y : κ → Torus) :
    divergenceX (∑ j ∈ I, A j • profile (pace.L d γ₁ N n) (r j) (K j) (ξ j) (Y j)) = 0 :=
  waves_solenoidal (pace.L_pos hd γ₁ N n) (fun j hj => (h.radius j hj).1)
    (fun j hj => (h.radius j hj).2.1) h.kernel ξ Y A

theorem PriorSmallAt.mass {pace : Pace} (h : PriorSmallAt pace d Q N n I level r A K ξ) (hd : 0 < d)
    (hN : 2 ≤ N) (Y : κ → Torus) :
    let l := pace.L d γ₁ N n
    let b := pace.B N n
    let Z := 48 * priorPulseFactor Q
    let J := gridProfileLogBase d γ₁ Q * m N n ^ 4
    let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
    (∫ x, ‖v x‖ ∂boxVolume l) ≤ 4*π * velocityCost * (Z*J) * b^(-(2/5:ℝ)) ∧
    (∫ x, ‖spatialGradient l⁻¹ v x‖ ∂boxVolume l) ≤ profileSlopeCost * Z * b^((1/20:ℝ)) :=
  small_sum_uniform (pace.L_pos hd γ₁ N n) (pace.B_pos N n) (fun j hj => (h.radius j hj).1)
    (fun j hj => (h.radius j hj).2.1) h.kernel h.direction (fun j hj => (h.radius j hj).2.2)
    h.amplitude (prior_grid_weight (pace := pace) h.count Q N)
    (mul_nonneg (gridProfileLogBase_pos d Q γ₁_pos.le).le (pow_nonneg (m_nonneg _ _) _))
    (fun j hj => (h.log j hj).trans (prior_gridProfileLog (pace := pace) hN hd (level j).isLt.le Q)) Y

@[expose] def priorCoreCost (Q : ℝ) := 2^3 * valueTailCost greenCost * (48 * priorPulseFactor Q)

theorem priorCoreCost_pos (Q : ℝ) : 0 < priorCoreCost Q := by
  have hv := value_cost_pos
  have ho := priorPulseFactor_pos Q
  unfold priorCoreCost
  positivity

private theorem PriorSmallAt.on_core {pace : Pace} {x t : Torus} (h : PriorSmallAt pace d Q N n I level r A K ξ)
    (hd : 0 < d) (hsep : ∀ j ∈ I, pace.L d γ₁ N n * separation (pace.B N n) ≤ flatDist x (Y j))
    (ht : flatDist t x ≤ pace.L d γ₁ N n * separation (pace.B N n)/2) :
    ‖(∑ j ∈ I, A j • profile (pace.L d γ₁ N n) (r j) (K j) (ξ j) (Y j)) t‖ ≤
      priorCoreCost Q * pace.B N n^(-(1/10:ℝ)) := by
  have hv := value_cost_pos
  exact (prior_family_on_core (pace.L_pos hd γ₁ N n) (pace.B_pos N n) h.radius h.kernel
    h.direction h.amplitude hsep ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (prior_grid_weight (pace := pace) h.count Q N) (by positivity))
      (Real.rpow_pos_of_pos (pace.B_pos N n) _).le)

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {w : ι → ℝ} {M t : ℝ} {e G : ℝ → ℝ} {X : GridIndex J → ℝ → Vec}

theorem PriorSmallAt.open_core {pace : Pace} (h : PriorSmallAt pace d Q N n I level r A K ξ) (hd : 0 < d)
    (hsep : ∀ p ∈ copies (openOrbits (pace.B N n) z t), ∀ j ∈ I,
      pace.L d γ₁ N n * separation (pace.B N n) ≤ flatDist (gridCopyPos (pace.L d γ₁ N n) X t p) (Y j))
    (hu : ∀ x, ‖u x‖ ≤ F * pace.B N n^((19/20:ℝ))) (hy : ∀ x, ‖y x‖ ≤ R) :
    let l := pace.L d γ₁ N n
    let b := pace.B N n
    let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
    ∀ i ∈ openOrbits b z t, ∀ x, flatDist x (scaledWrap l (X i t)) ≤ l * separation b/2 →
      ‖(u+v+y) x‖ ≤ F * b^((19/20:ℝ)) + priorCoreCost Q * b^(-(1/10:ℝ)) + R := by
  intro l b v i hi x hx
  have hs := hsep (i,1) (copies_mem.mpr hi)
  simp only [gridCopyPos,act_one] at hs
  simp only [Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hu x) (h.on_core hd hs hx))) (hy x))

theorem eventual_gridMixStress (hd : 0 < d) (Q : ℝ) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {κ ι : Type} {I : Finset κ} {level : κ → Fin n}
      {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus}
      {u y : Slice} {J : Finset ℤ} {z : ↥J → OptionSpace ι} {w : ι → ℝ} {M t : ℝ}
      {e G : ℝ → ℝ} {k : Hill.Kernel} {X : GridIndex J → ℝ → Vec},
      let l := pace.L d γ₁ N n
      let b := pace.B N n
      let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
      PriorSmallAt pace d Q N n I level r A K ξ →
      (∀ i, 0 < w i) → 0 < M → (∀ s, G s ≤ 10) → k.rOut ≤ 1 →
      (∀ i ∈ activeOrbits Q w b M e G z t, l*gridRadius Q w b z i ≤ 1/100) →
      GridSeparated l b z X t →
      (∀ p ∈ copies (openOrbits b z t), ∀ j ∈ I,
        l * separation b ≤ flatDist (gridCopyPos l X t p) (Y j)) →
      SmoothSlice u → divergenceX u = 0 →
      (∀ x, ‖u x‖ ≤ F * b^((19/20:ℝ))) →
      (∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ H * b^((7/5:ℝ))) →
      SmoothSlice y → (∀ x, ‖y x‖ ≤ 1) → (∀ x, ‖spatialGradient l⁻¹ y x‖ ≤ 1) →
      StressPrice l⁻¹ (gridMixStress l Q w b M e G z k X t u v y) (η b γ₂) 1 := by
  have hZ : 0 ≤ 48 * priorPulseFactor Q := mul_nonneg (by norm_num) (priorPulseFactor_pos Q).le
  filter_upwards [eventually_ge_atTop 2, eventual_grid_mix (pace := pace) hd Q hZ hF hH] with N hN hm
  intro n κ ι I level A r K ξ Y u y J z w M t e G k X l b v
    h hw hM hG hk hr hsep hxy hu hu₀ h₀ h₁ hy hy₀ hy₁
  let S (j : κ) := priorPulseFactor Q * (pace.B N (level j)/pace.B N n)
  let J' (j : κ) := gridProfileLog (pace.L d γ₁ N (level j)) (pace.B N (level j)) Q
  have hp (j : κ) : 0 ≤ J' j := zero_le_one.trans (gridProfileLog_ge _ _ _)
  have hs (j : κ) : 0 ≤ S j := mul_nonneg (priorPulseFactor_pos Q).le
    (div_pos (pace.B_pos N _) (pace.B_pos N _)).le
  obtain ⟨hf,ht⟩ := hm n I S J' (fun j _ => hs j) (prior_grid_weight (pace := pace) h.count Q N)
    (fun j _ => ⟨hp j,prior_gridProfileLog (pace := pace) hN hd (level j).isLt.le Q⟩)
  have htensor := gridMixStress_actual (pace.L_pos hd γ₁ N n) (pace.B_ge_one N n) hw hM hG hk hr hsep
    h.radius h.kernel h.direction h.amplitude
    (fun j hj => ⟨hp j,h.log j hj⟩)
    (fun p hp => hxy p (copies_mem.mpr (activeOrbits_subset (copies_mem.mp hp))))
    hu hu₀ h₀ h₁ hy hy₀ hy₁
  exact ⟨htensor.smooth,htensor.mass.trans ht,htensor.div.trans hf⟩

end CriticalNS.Scheme

end Shard_PriorGridInteraction

section Shard_PriorCopies

/-! Uniformly retain radii, amplitudes, and copies of prior generations in current normalized coordinates. Split kernels use fixed radii, and pointwise-in-time estimates count only active copies. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {p : Copy w}

@[expose] def repOf (p : Copy w) : Rep w := ⟨p.1,p.2.1⟩

@[expose] def ratio (d g : ℝ) (N n j : ℕ) :=
  clockRatio (pace.B N j) (pace.B N n) (pace.L d g N j) (pace.L d g N n)

@[expose] def factor (d g : ℝ) (N n j : ℕ) :=
  U (pace.B N j) (pace.L d g N j) / U (pace.B N n) (pace.L d g N n)

@[expose] def currentRadius (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (p : Copy w) :=
  pace.L d g N p.1 / pace.L d g N n * (w p.1).radius Q (pace.B N p.1) p.2.1

@[expose] def currentAmplitude (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (p : Copy w) :=
  factor pace d g N n p.1 * (w p.1).amp Q (pace.B N p.1) p.2.1 (ratio pace d g N n p.1*t)

@[expose] def currentAxis (w : Fin n → SavedWave) (p : Copy w) :=
  gridCopyDir (w p.1).z p.2

@[expose] def currentKernel (w : Fin n → SavedWave) (p : Copy w) := (w p.1).K

@[expose] def currentCenter (w : Fin n → SavedWave) (d g : ℝ) (N : ℕ) (t : ℝ) (p : Copy w) :=
  act p.2.2 (centers pace w d g N (repOf p) t)

@[expose] def contribution (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (p : Copy w) :=
  currentAmplitude pace w Q d g N t p • profile (pace.L d g N n) (currentRadius pace w Q d g N p)
    (currentKernel w p) (currentAxis w p) (currentCenter pace w d g N t p)

@[expose] def live (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (j : Fin n) :=
  let v := w j
  copies (activeOrbits Q v.d (pace.B N j) v.m₀ v.e v.G v.z (ratio pace d g N n j*t))

@[expose] def active (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) :=
  Finset.univ.sigma (live pace w Q d g N t)

@[expose] def narrow (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) :=
  (active pace w Q d g N t).filter (fun p => currentRadius pace w Q d g N p < pace.B N n ^ (-(9/20:ℝ)))

@[expose] def wide (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) :=
  (active pace w Q d g N t).filter (fun p => pace.B N n ^ (-(9/20:ℝ)) ≤ currentRadius pace w Q d g N p)

@[expose] def smallField (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ p ∈ narrow pace w Q d g N t, contribution pace w Q d g N t p

@[expose] def broadField (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ p ∈ wide pace w Q d g N t, contribution pace w Q d g N t p

private theorem mem_active : p ∈ active pace w Q d g N t ↔ p.2 ∈ live pace w Q d g N t p.1 :=
  Finset.mem_sigma.trans (and_iff_right (Finset.mem_univ _))

theorem active_mem (hp : p ∈ active pace w Q d g N t) :
    p.2.1 ∈ (w p.1).reps ∧ ratio pace d g N n p.1*t ∈ gridWindow (pace.B N p.1) p.2.1 :=
  mem_openOrbits.mp (mem_activeOrbits.mp (copies_mem.mp ((mem_active pace).mp hp))).1

private theorem sigma_fiber_bound {ι : Type} [DecidableEq ι] [Fintype ι] {κ : ι → Type} {v : ∀ j, Finset (κ j)}
    {I : Finset (Sigma κ)} (h : I ⊆ Finset.univ.sigma v) (j : ι) :
    (I.filter (fun p => p.1 = j)).card ≤ (v j).card := by
  let f : κ j ↪ Sigma κ := ⟨fun p => ⟨j,p⟩,fun a b => by simp⟩
  have hs : I.filter (fun p => p.1 = j) ⊆ (v j).map f := by
    rintro ⟨k,p⟩ hp
    obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hp
    change k = j at hk
    subst k
    exact Finset.mem_map.mpr ⟨p,(Finset.mem_sigma.mp (h hp)).2,rfl⟩
  exact (Finset.card_le_card hs).trans_eq (Finset.card_map _)

private theorem active_level_card {I : Finset (Copy w)} (h : I ⊆ active pace w Q d g N t) (j : Fin n) :
    (I.filter (fun p => p.1 = j)).card ≤ 48 :=
  (sigma_fiber_bound (v := live pace w Q d g N t) h j).trans (activeCopies_card (pace.B_pos N j))

theorem wave_split (w : Fin n → SavedWave) (Q : ℝ) (hd : 0 < d) (g : ℝ) (N : ℕ) (t : ℝ) :
    (∑ j : Fin n, factor pace d g N n j • (w j).wave Q (pace.B N j) (pace.L d g N j)
      (ratio pace d g N n j*t)) = broadField pace w Q d g N t + smallField pace w Q d g N t := by
  have hs : (∑ p ∈ active pace w Q d g N t, contribution pace w Q d g N t p) =
      broadField pace w Q d g N t + smallField pace w Q d g N t := by
    rw [broadField,smallField,wide,narrow,← Finset.sum_filter_add_sum_filter_not
      (active pace w Q d g N t) (fun p => pace.B N n ^ (-(9/20:ℝ)) ≤ currentRadius pace w Q d g N p)
      (contribution pace w Q d g N t)]
    simp only [not_le]
  rw [← hs,active,Finset.sum_sigma]
  exact Finset.sum_congr rfl (fun j _ => prior_gridWave (pace.L_pos hd g N n) (pace.B_pos N j) _)

end Prior


end CriticalNS.Scheme

end Shard_PriorCopies

section Shard_PriorBounds

/-! Termwise estimates of finite prior-generation families in current coordinates. Narrow kernels directly supply the radius, logarithm, and energy needed for mixing terms, while broad kernels sum without losing generations. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {p : Copy w}

private theorem Valid.packet {pace : Pace} (h : Valid pace w Q d g N) (hd : 0 < d) (hp : p ∈ active pace w Q d g N t) :
    let r := currentRadius pace w Q d g N p
    let l := pace.L d g N n
    0 < r ∧ l*r ≤ 1/100 ∧ ‖currentAxis w p‖ = 1 ∧
      |currentAmplitude pace w Q d g N t p| * r ≤
        priorPulseFactor Q * (pace.B N p.1 / pace.B N n) * √(pace.B N n) ∧
      profileLog (l*r) ≤ gridProfileLog (pace.L d g N p.1) (pace.B N p.1) Q :=
  prior_gridCopy (pace.L_pos hd g N n) (pace.L_pos hd g N p.1) (pace.B_pos N p.1) (pace.B_pos N n)
    (h p.1).bands (h p.1).gate (h p.1).gap ((mem_active pace).mp hp)
    ((h p.1).small _ (active_mem (pace := pace) hp).1)

theorem Valid.small {pace : Pace} (h : Valid pace w Q d γ₁ N) (hd : 0 < d) (t : ℝ) :
    PriorSmallAt pace d Q N n (narrow pace w Q d γ₁ N t) Sigma.fst (currentRadius pace w Q d γ₁ N)
      (currentAmplitude pace w Q d γ₁ N t) (currentKernel w) (currentAxis w) := by
  have hi : narrow pace w Q d γ₁ N t ⊆ active pace w Q d γ₁ N t := Finset.filter_subset _ _
  refine ⟨active_level_card (pace := pace) hi,?_,fun p _ => (h p.1).kernel,
    fun p hp => (h.packet hd (hi hp)).2.2.1,fun p hp => (h.packet hd (hi hp)).2.2.2.1,
    fun p hp => (h.packet hd (hi hp)).2.2.2.2⟩
  intro p hp
  have hh := h.packet hd (hi hp)
  exact ⟨hh.1,hh.2.1,(Finset.mem_filter.mp hp).2.le⟩

@[expose] def wideValue (Q : ℝ) := valueTailCost greenCost * (48 * priorPulseFactor Q)
@[expose] def wideGradient (Q : ℝ) := gradientTailCost greenCost * (48 * priorPulseFactor Q)

theorem wideValue_pos (Q : ℝ) : 0 < wideValue Q :=
  mul_pos value_cost_pos (mul_pos (by norm_num) (priorPulseFactor_pos Q))

theorem wideGradient_pos (Q : ℝ) : 0 < wideGradient Q :=
  mul_pos gradient_cost_pos (mul_pos (by norm_num) (priorPulseFactor_pos Q))

theorem Valid.broad {pace : Pace} (h : Valid pace w Q d g N) (hd : 0 < d) (t : ℝ) :
    let v := broadField pace w Q d g N t
    SmoothSlice v ∧ divergenceX v = 0 ∧
    ∀ x, ‖v x‖ ≤ wideValue Q * pace.B N n^((19/20:ℝ)) ∧
      ‖spatialGradient (1/pace.L d g N n) v x‖ ≤ wideGradient Q * pace.B N n^((7/5:ℝ)) := by
  have hi : wide pace w Q d g N t ⊆ active pace w Q d g N t := Finset.filter_subset _ _
  have hl := pace.L_pos hd g N n
  have hpkt := fun (p : Copy w) (hp : p ∈ wide pace w Q d g N t) => h.packet hd (hi hp)
  have hr := fun p hp => (hpkt p hp).1
  have hs := fun p hp => (hpkt p hp).2.1
  have hk : ∀ p ∈ wide pace w Q d g N t, (currentKernel w p).rOut ≤ 1 := fun p _ => (h p.1).kernel
  refine ⟨smoothSlice_sum _ (smooth_wave_family hl hr hs hk (currentAxis w) (currentCenter pace w d g N t)),
    waves_solenoidal hl hr hs hk _ _ _,?_⟩
  intro x
  rw [one_div]
  exact broad_sum (A := currentAmplitude pace w Q d g N t) hl (pace.B_pos N n)
    (fun p hp => (Finset.mem_filter.mp hp).2) hs hk
    (fun p hp => (h.packet hd (hi hp)).2.2.1)
    (fun p hp => (h.packet hd (hi hp)).2.2.2.1)
    (prior_grid_weight (pace := pace) (level := Sigma.fst) (active_level_card (pace := pace) hi) Q N) (currentCenter pace w d g N t) x

end Prior


end CriticalNS.Scheme

end Shard_PriorBounds

section Shard_SavedOrbit

/-! For a single full rotated orbit, the amplitude vanishes outside the window. Clamping the evaluation center to the closed window proves pointwise full-time continuity without constraining paths outside the window. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {Q b l t : ℝ}

namespace SavedWave
variable {w : SavedWave} {i : GridIndex w.cells}

@[expose] def stroke (w : SavedWave) (Q b l : ℝ) (i : GridIndex w.cells) (t : ℝ) :=
  pulseOrbit (periodVelocity (l*w.radius Q b i) w.K) (gridDir w.z i)
    (scaledWrap l (w.path i t)) (w.amp Q b i t)

private theorem stroke_zero (h : w.amp Q b i t = 0) (l : ℝ) : w.stroke Q b l i t = 0 := by
  funext x
  simp [stroke,pulseOrbit,h]

private theorem stroke_inactive (hb : 0 < b)
    (hi : i ∉ activeOrbits Q w.d b w.m₀ w.e w.G w.z t) (l : ℝ) :
    w.stroke Q b l i t = 0 := by
  apply stroke_zero
  by_cases h : i ∈ openOrbits b w.z t
  · exact by_contra fun h' => hi (mem_activeOrbits.mpr ⟨h,h'⟩)
  exact gridAmplitude_off hb h

private theorem stroke_clamp (w : SavedWave) (Q : ℝ) (hb : 0 < b) (l : ℝ) (i : GridIndex w.cells)
    (t : ℝ) :
    w.stroke Q b l i t =
      pulseOrbit (periodVelocity (l*w.radius Q b i) w.K) (gridDir w.z i)
        (scaledWrap l (w.path i (projIcc (gridStart b i) (gridStop b i) (gridEdge_order hb i) t)))
        (w.amp Q b i t) := by
  by_cases ht : t ∈ gridWindow b i
  · rw [projIcc_of_mem (gridEdge_order hb i) ht]
    rfl
  have ha : w.amp Q b i t = 0 :=
    gridAmplitude_off hb (fun h => ht (mem_openOrbits.mp h).2)
  funext x
  simp [stroke,pulseOrbit,ha]

private theorem Valid.stroke_continuous (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l)
    (hi : i ∈ w.reps) (x : Torus) : Continuous (fun t => w.stroke Q b l i t x) := by
  let c := projIcc (gridStart b i) (gridStop b i) (gridEdge_order hb i)
  have hp : Continuous (fun t => w.path i (c t)) :=
    (h.speed i hi).continuousOn.comp_continuous
      (continuous_subtype_val.comp (LipschitzWith.projIcc (gridEdge_order hb i)).continuous)
      (fun t => (c t).property)
  have hpos : Continuous (fun t => scaledWrap l (w.path i (c t))) :=
    wrap_continuous.comp (hp.const_smul l)
  simp only [stroke_clamp w Q hb l i,pulseOrbit]
  refine continuous_finsetSum _ (fun a _ => (h.continuous i hi).smul ?_)
  exact (smooth_periodVelocity (mul_pos hl (h.radius_pos hb hi)) (h.support hb hl hi)
    (rotate a (gridDir w.z i))).continuous.comp
      (continuous_const.sub ((continuous_act a).comp hpos))

end SavedWave


end CriticalNS.Scheme

end Shard_SavedOrbit

section Shard_PriorBroad

/-! Broad kernels are selected over whole windows and represented by time-independent orbit families. Each representative is included together with its full set of rotated copies, preserving equivariance of the drift. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {p : Copy w}

@[expose] def broadReps (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) :=
  (all w).filter (fun j => pace.B N n ^ (-(9/20:ℝ)) ≤
    pace.L d g N j.1 / pace.L d g N n * (w j.1).radius Q (pace.B N j.1) j.2)

@[expose] def orbitValue (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (j : Rep w) :=
  factor pace d g N n j.1 • (w j.1).stroke Q (pace.B N j.1) (pace.L d g N j.1) j.2
    (ratio pace d g N n j.1 * t)

private theorem orbit_expand (w : Fin n → SavedWave) (Q : ℝ) (hd : 0 < d) (g : ℝ)
    (N : ℕ) (t : ℝ) (j : Fin n) (i : GridIndex (w j).cells) :
    (∑ a : Gamma, contribution pace w Q d g N t ⟨j,i,a⟩) = orbitValue pace w Q d g N t ⟨j,i⟩ := by
  funext x
  simp only [contribution,currentAmplitude,currentRadius,currentKernel,currentAxis,currentCenter,
    orbitValue,repOf,centers,SavedWave.position,SavedWave.stroke,Pi.smul_apply,pulseOrbit,
    Finset.sum_apply,Finset.smul_sum,smul_smul,prior_profile (pace.L_pos hd g N n)]
  rfl

private theorem broad_eq (w : Fin n → SavedWave) (Q : ℝ) (hd : 0 < d) (g : ℝ) (N : ℕ) (t : ℝ) :
    broadField pace w Q d g N t = ∑ j ∈ broadReps pace w Q d g N, orbitValue pace w Q d g N t j := by
  classical
  rw [broadField,wide,Finset.sum_filter,active,Finset.sum_sigma,broadReps,Finset.sum_filter,
    all,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [live,copies,Finset.sum_product]
  let S := fun i : GridIndex (w j).cells => pace.B N n ^ (-(9/20:ℝ)) ≤
    pace.L d g N j / pace.L d g N n * (w j).radius Q (pace.B N j) i
  let I := activeOrbits Q (w j).d (pace.B N j) (w j).m₀ (w j).e (w j).G (w j).z (ratio pace d g N n j*t)
  have hI : I ⊆ (w j).reps := fun i hi => (mem_openOrbits.mp (activeOrbits_subset hi)).1
  rw [← Finset.sum_subset hI (f := fun i => if S i then orbitValue pace w Q d g N t ⟨j,i⟩ else 0)
    (fun i _ hi => by simp [orbitValue,SavedWave.stroke_inactive (pace.B_pos N j) hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : S i
  · have hh (a : Gamma) : pace.B N n ^ (-(9/20:ℝ)) ≤ currentRadius pace w Q d g N ⟨j,i,a⟩ := h
    simp only [hh,ite_true,ite_eq_left h]
    exact orbit_expand (pace := pace) w Q hd g N t j i
  have hh (a : Gamma) : ¬pace.B N n ^ (-(9/20:ℝ)) ≤ currentRadius pace w Q d g N ⟨j,i,a⟩ := h
  simp only [hh,ite_false,ite_eq_right h,Finset.sum_const_zero]

end Prior


namespace Prior
variable {w : Fin n → SavedWave}

theorem Valid.broad_continuous {pace : Pace} (h : Valid pace w Q d g N) (hd : 0 < d) (x : Torus) :
    Continuous (fun t => broadField pace w Q d g N t x) := by
  simp only [broad_eq (pace := pace) w Q hd g N,Finset.sum_apply]
  refine continuous_finsetSum _ (fun j hj => ?_)
  have hs := mem_all.mp (Finset.mem_filter.mp hj).1
  have hc := (h j.1).stroke_continuous (pace.B_pos N _) (pace.L_pos hd g N _) hs x
  exact (hc.comp (continuous_const.mul continuous_id)).const_smul _

theorem Valid.broad_equivariant {pace : Pace} (h : Valid pace w Q d g N) (hd : 0 < d) (t : ℝ) :
    Equivariant (broadField pace w Q d g N t) := by
  rw [broad_eq (pace := pace) w Q hd g N,equivariant_iff_push]
  intro a
  rw [push_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hs := mem_all.mp (Finset.mem_filter.mp hj).1
  exact (equivariant_iff_push _).mp (equivariant_scale
    ((h j.1).representative (pace.B_pos N _) (pace.L_pos hd g N _) hs _) _) a

end Prior


end CriticalNS.Scheme

end Shard_PriorBroad
