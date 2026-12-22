module

public import CriticalNS.Vortex.PositiveLemma
public import CriticalNS.Vortex.PathDual
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 主脉冲的物理起点测度与理想张量的时间积分。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse
open scoped ENNReal

variable {D γ ℓ τ Q d : ℝ} {m f : Torus → ℝ}

def startWeight (D γ ℓ : ℝ) (m : Torus → ℝ) :=
  weightedLaw (boxVolume D⁻¹) (fun y => m y / (2*π*γ*c₂*ℓ))

theorem startWeight_mass (D : ℝ) (hg : 0 < γ) (hl : 0 < ℓ)
    (hm : Continuous m) (hp : ∀ x, 0 ≤ m x) :
    startWeight D γ ℓ m univ = ENNReal.ofReal ((∫ x, |m x| ∂boxVolume D⁻¹) / (2*π*γ*c₂*ℓ)) := by
  have h := c₂_pos
  rw [startWeight, weightedLaw_univ ((hm.div_const _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (fun x => div_nonneg (hp x) (by positivity)), integral_div]
  simp_rw [abs_of_nonneg (hp _)]

def impulse (D γ ℓ τ : ℝ) (e : Dir) (i j : Axis) (f : Torus → ℝ) (y : Torus) :=
  2*π*γ*ℓ*τ * dyad e i j * ∫ s, primarySq s * f (y + shift D ℓ e s)

theorem time_rescale (ht : 0 < τ) (a : ℝ) (g : ℝ → ℝ) :
    (∫ t, g ((t-a)/τ)) = τ * ∫ s, g s := by
  have h := Measure.integral_comp_smul_of_nonneg volume g τ⁻¹ (hR := (inv_pos.mpr ht).le)
  rw [show (fun t => g ((t-a)/τ)) = (fun t => g (τ⁻¹ • (t + -a))) from by
    ext t; simp [div_eq_mul_inv,sub_eq_add_neg,mul_comm],
    integral_add_right_eq_self (fun z => g (τ⁻¹ • z)) (-a)]
  simpa using h

theorem chosen_mass (D : ℝ) (hg : 0 < γ) (hl : 0 < ℓ) (ht : 0 < τ) (a : ℝ)
    (e : Dir) (i j : Axis) (f : Torus → ℝ) (y : Torus) :
    (∫ t, 2*π*primaryRadius γ τ ℓ ^ 3 * waveAmplitude ℓ τ a t ^ 2 *
      dyad e i j * f (y + shift D ℓ e ((t-a)/τ))) = impulse D γ ℓ τ e i j f y := by
  let g := fun s => primarySq s * f (y + shift D ℓ e s)
  calc
    _ = ∫ t, 2*π*γ*ℓ * dyad e i j * g ((t-a)/τ) := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp [waveAmplitude, primaryAmp, g, primarySq]
      rw [primary_cube hg ht hl]
      field_simp
    _ = _ := by rw [integral_const_mul, time_rescale ht]; unfold impulse; dsimp [g]; ring

theorem startWeight_impulse (hD : 0 < D) (hg : 0 < γ) (hl : 0 < ℓ) (τ : ℝ)
    (e : Dir) (i j : Axis) (hm : Continuous m) (hp : ∀ x, 0 ≤ m x) (hf : Continuous f) :
    (∫ y, impulse D γ ℓ τ e i j f y ∂startWeight D γ ℓ m) =
      τ * ∫ z, averagePath D ℓ e m z * dyad e i j * f z ∂boxVolume D⁻¹ := by
  have hc := c₂_pos
  have he : averagePath D ℓ e m = pathMean (pathLaw D ℓ e) m :=
    funext fun x => (pathMean_eq D ℓ e hm x).symm
  rw [he, startWeight, integral_weightedLaw (hm.div_const _).measurable
    (fun x => div_nonneg (hp x) (by positivity))]
  simp_rw [mul_right_comm (pathMean _ _ _) (dyad e i j)]
  rw [integral_mul_const,path_dual_physical hD ℓ e hm hf,← integral_mul_const,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [smul_eq_mul,impulse]
  field_simp

theorem startWeight_finite (D : ℝ) (hg : 0 < γ) (hl : 0 < ℓ) (hm : Continuous m)
    (hp : ∀ x, 0 ≤ m x) : IsFiniteMeasure (startWeight D γ ℓ m) :=
  ⟨by rw [startWeight_mass D hg hl hm hp]; exact ENNReal.ofReal_lt_top⟩

def bandCost (Q γ : ℝ) := densityCost Q / (2*π*γ*c₂*travel Q)

theorem densityCost_nonneg (hQ : 0 < Q) : 0 ≤ densityCost Q :=
  mul_nonneg (mul_nonneg (by norm_num) (lowCost_nonneg (by positivity)))
    (integral_nonneg fun z => (kernel_pos z).le)

theorem bandCost_nonneg (hQ : 0 < Q) (hg : 0 < γ) : 0 ≤ bandCost Q γ := by
  have hc := c₂_pos
  have ht := travel_pos Q
  exact div_nonneg (densityCost_nonneg hQ) (by positivity)

/-- 先保留九个方向的精确质量。 -/
theorem bandMass_eq {w : Dir → Torus → ℝ} (D : ℝ) (hg : 0 < γ) (hl : 0 < ℓ)
    (hw : ∀ e, Continuous (w e)) (hp : ∀ e x, 0 ≤ w e x) :
    (∑ e, startWeight D γ ℓ (w e) univ) =
      ENNReal.ofReal ((∑ e, ∫ x, |w e x| ∂boxVolume D⁻¹) / (2*π*γ*c₂*ℓ)) := by
  have hc := c₂_pos
  simp_rw [startWeight_mass D hg hl (hw _) (hp _)]
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun e _ => div_nonneg
    (integral_nonneg fun _ => abs_nonneg _) (by positivity)]

theorem bandMass_le {w : Dir → Torus → ℝ} {H : TensorField} {ρ : ℝ}
    (D : ℝ) (hg : 0 < γ) (hQ : 0 < Q) (hd : 0 < d)
    (hw : ∀ e, Continuous (w e)) (hp : ∀ e x, 0 ≤ w e x)
    (hm : (∑ e, ∫ x, |w e x| ∂boxVolume D⁻¹) ≤ densityCost Q * tensorMass (boxVolume D⁻¹) H)
    (hH : tensorMass (boxVolume D⁻¹) H ≤ ρ * min d 1) :
    (∑ e, startWeight D γ (travelLength Q d) (w e) univ) ≤ ENNReal.ofReal (bandCost Q γ * ρ) := by
  have hc := c₂_pos
  have ht := travel_pos Q
  have hd' := lt_min hd zero_lt_one
  rw [bandMass_eq D hg (travelLength_pos Q hd) hw hp, travelLength]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right (hm.trans
    (mul_le_mul_of_nonneg_left hH (densityCost_nonneg hQ))) (by positivity)).trans_eq
  unfold bandCost
  field_simp

theorem bandImpulse_eq {w : Dir → Torus → ℝ} {H : TensorField} {ρ : Torus → ℝ}
    {S : Finset Freq} (hD : 0 < D) (hg : 0 < γ) (hl : 0 < ℓ) (τ : ℝ)
    (hw : ∀ e, w e ∈ band S) (hp : ∀ e x, 0 ≤ w e x)
    (he : ∀ x i j, ∑ e, averagePath D ℓ e (w e) x * dyad e i j = H i j x + ρ x * Hill.axis i j)
    (i j : Axis) (hf : Continuous f) :
    (∑ e, ∫ y, impulse D γ ℓ τ e i j f y ∂startWeight D γ ℓ (w e)) =
      τ * ∫ z, (H i j z + ρ z * Hill.axis i j) * f z ∂boxVolume D⁻¹ := by
  have hc (e : Dir) : Continuous (averagePath D ℓ e (w e)) := by
    rw [show averagePath D ℓ e (w e) = pathMean (pathLaw D ℓ e) (w e) from
      funext fun x => (pathMean_eq D ℓ e (hw e).1.continuous x).symm]
    exact (pathMean_mem_band _ (hw e)).1.continuous
  simp_rw [startWeight_impulse hD hg hl τ _ i j (hw _).1.continuous (hp _) hf]
  have hi (e : Dir) : Integrable (fun z => averagePath D ℓ e (w e) z * dyad e i j * f z)
      (boxVolume D⁻¹) := (((hc e).mul continuous_const).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun e _ => hi e]
  simp_rw [← Finset.sum_mul, he]

theorem impulse_continuous (D γ ℓ τ : ℝ) (e : Dir) (i j : Axis) (hf : Continuous f) :
    Continuous (impulse D γ ℓ τ e i j f) := by
  have h := continuous_parametric_integral_of_continuous (μ := pathLaw D ℓ e)
    (f := fun x y : Torus => f (x+y)) (hf.comp (continuous_fst.add continuous_snd)) isCompact_univ
  rw [Measure.restrict_univ] at h
  have he (x : Torus) : (∫ y, f (x+y) ∂pathLaw D ℓ e) =
      c₂⁻¹ * ∫ s, primarySq s * f (x + shift D ℓ e s) :=
    integral_densityLaw (shift_continuous D ℓ e).measurable primarySq_measurable primarySq_nonneg
      c₂_pos (f := fun y => f (x+y)) (hf.comp (continuous_const.add continuous_id)).stronglyMeasurable
  have h' := (continuous_const (y := c₂)).mul h
  change Continuous (fun x => c₂ * ∫ y, f (x+y) ∂pathLaw D ℓ e) at h'
  simp_rw [he, mul_inv_cancel_left₀ c₂_pos.ne'] at h'
  exact continuous_const.mul h'

end CriticalNS.Scheme
