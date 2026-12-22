module

public import CriticalNS.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Basic Properties of Prescribed-Energy Profiles and Lebesgue Interpolation

Establishes probability-measure normalization on `𝕋³`, zero-solution properties, equivalence
between kinetic-energy vanishing and almost-everywhere rest, internal localization-constant
scaling (`small_coefficient`), and `L^p`–`L^∞` norm interpolation.
-/

public section
noncomputable section
namespace CriticalNS
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal

/-- Torus fundamental-cube radial shell collar margin (`1 / 40`), ensuring six nested
localization collars around any center fit inside the fundamental domain `[-1/2, 1/2)³`. -/
def shellCollarMargin : ℝ := 1 / 40

theorem shellCollarMargin_pos : 0 < shellCollarMargin := by norm_num [shellCollarMargin]

instance dxProbability : IsProbabilityMeasure dx := by
  unfold dx
  infer_instance

theorem volume_one : dx.real univ = 1 := by simp [measureReal_def]

theorem energy_const (v : Vec) (t : ℝ) :
    energy (fun _ _ => v) t = ‖v‖ ^ 2 := by
  simp [energy, integral_const]

theorem const_not_meanZero {v : Vec} (hv : v ≠ 0) :
    ¬ MeanZero (fun _ _ => v) := by
  intro h
  exact hv (by simpa [integral_const, volume_one] using h 0)

theorem energy_nonneg (u : Velocity) (t : ℝ) : 0 ≤ energy u t :=
  integral_nonneg fun _ => sq_nonneg _

theorem energy_eq_zero_iff {u : Velocity} {t : ℝ} (h : MemLp (u t) 2 dx) :
    energy u t = 0 ↔ AtRest (u t) := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  unfold energy AtRest
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  simp only [EventuallyEq, Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero]

theorem Profile.memLp_two {E : ℝ → ℝ} {u : Velocity} (h : Profile E u) (t : ℝ) :
    MemLp (u t) 2 dx := by
  simpa using (h.continuous_lp 2 (by norm_num) (by norm_num)).memLp t

theorem Profile.rest_iff {E : ℝ → ℝ} {u : Velocity} (h : Profile E u) (t : ℝ) :
    AtRest (u t) ↔ E t = 0 := by
  rw [← h.energy_eq t, energy_eq_zero_iff (h.memLp_two t)]

theorem LipEnergy.of_smooth {E : ℝ → ℝ} (h0 : ∀ t, 0 ≤ E t) (hs : ContDiff ℝ ∞ E)
    (hc : HasCompactSupport E) : LipEnergy E :=
  ⟨h0, hc, hs.lipschitzWith_of_hasCompactSupport hc (by simp)⟩

theorem timeSupport_of_energy {u : Velocity} {E : ℝ → ℝ}
    (h : ∀ t, MemLp (u t) 2 dx) (he : ∀ t, energy u t = E t) :
    timeSupport u = tsupport E := by
  unfold timeSupport tsupport
  congr 1
  ext t
  change (¬ AtRest (u t)) ↔ E t ≠ 0
  rw [← he t, ne_eq, energy_eq_zero_iff (h t)]

theorem curlSupport_empty_of_rest {f : Slice} (h : AtRest f) : curlSupport f = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  refine hx ⟨univ, isOpen_univ, mem_univ _, ?_⟩
  intro ψ _ _ i j
  apply integral_congr_ae
  filter_upwards [show f =ᵐ[dx] 0 from h] with y hy
  simp [hy]

theorem solvesOn_zero (I : Set ℝ) : SolvesOn I 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact aestronglyMeasurable_zero
  · intro K _ _
    exact MemLp.zero
  · intro ψ _
    have hz : divPair 0 ψ = 0 := by ext z; simp [divPair]
    simp [hz]
  · intro φ _ _
    have hz : momentumPair 0 φ = 0 := by ext z; simp [momentumPair]
    simp [hz]

theorem continuousLp_zero (p : ℝ) : ContinuousLp p 0 := by
  refine ⟨fun _ => MemLp.zero, fun _ => ?_⟩
  simp

theorem continuousW1p_zero (p : ℝ) : ContinuousW1p p 0 := by
  refine ⟨continuousLp_zero p, fun _ => ⟨0, continuousLp_zero p, ?_⟩⟩
  simp [WeakPartial]

theorem profile_zero : Profile 0 0 := by
  have he : ∀ t, energy 0 t = (0 : ℝ → ℝ) t := by simp [energy]
  exact ⟨solvesOn_zero _, by simp [MeanZero], he,
    timeSupport_of_energy (fun _ => MemLp.zero) he,
    fun q _ _ => continuousLp_zero q, fun p _ _ => continuousW1p_zero p,
    by simp⟩

theorem localized_zero (x₀ : Torus) (c : ℝ) :
    ∃ u : Velocity, Profile 0 u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (0 : ℝ)} := by
  refine ⟨0, profile_zero, fun t => ?_⟩
  rw [curlSupport_empty_of_rest (f := (0 : Velocity) t) EventuallyEq.rfl]
  exact empty_subset _

/-- Shrinks any user-prescribed localization factor `c > 0` to an admissible internal collar
factor `0 < b ≤ c` satisfying `b √a < 1 / 40`. -/
theorem small_coefficient (a c : ℝ) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ b ≤ c ∧ b * Real.sqrt a < 1 / 40 := by
  have hp : 0 < Real.sqrt a + 1 := by positivity
  refine ⟨min c ((1 / 40) / (Real.sqrt a + 1)), lt_min hc (by positivity), min_le_left _ _, ?_⟩
  have h := (le_div_iff₀ hp).mp (min_le_right c ((1 / 40) / (Real.sqrt a + 1)))
  have hpos : 0 < min c ((1 / 40) / (Real.sqrt a + 1)) := lt_min hc (by positivity)
  nlinarith

theorem continuous_flatDist (x₀ : Torus) : Continuous (fun x => flatDist x x₀) := by
  unfold flatDist
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).dist continuous_const).pow 2)

section
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
variable {f : X → F} {p q A D : ℝ}

theorem lp_rpow_eq_integral (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hi : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hi _),
    Real.rpow_inv_rpow hi hp.ne']

theorem integral_norm_power (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun x => ‖f x‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

/-- Interpolation of `L^q` between `L^p` and `L^∞` (`0 < p ≤ q`). -/
theorem lp_interpolate (hp : 0 < p) (hpq : p ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (ha : (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ A)
    (hd : ∀ᵐ x ∂μ, ‖f x‖ ≤ D)
    (hf' : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal ≤ A ^ (p / q) * D ^ (1 - p / q) := by
  have hq := hp.trans_le hpq
  have hp' := sub_nonneg.mpr hpq
  have hi : (∫ x, ‖f x‖ ^ q ∂μ) ≤ (∫ x, ‖f x‖ ^ p ∂μ) * D ^ (q - p) := by
    rw [← integral_mul_const]
    refine integral_mono_ae (integral_norm_power hq hf)
      ((integral_norm_power hp hf').mul_const _) ?_
    filter_upwards [hd] with x hx
    have he : ‖f x‖ ^ q = ‖f x‖ ^ p * ‖f x‖ ^ (q - p) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hp.le hp', add_sub_cancel]
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx hp') (by positivity)
  apply (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by positivity) hq).mp
  rw [lp_rpow_eq_integral hq hf, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hA, ← Real.rpow_mul hD, div_mul_cancel₀ _ hq.ne',
    sub_mul, one_mul, div_mul_cancel₀ _ hq.ne']
  rw [← lp_rpow_eq_integral hp hf'] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg ha hp.le)
    (by positivity))

end

end CriticalNS
