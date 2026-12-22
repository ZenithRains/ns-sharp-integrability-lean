module

public import CriticalNS.Vortex.PrimaryWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 识别真实主脉冲的理想源。整窗振幅导数与位置概率使用同一条轨道。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse ChoiceSpace
open scoped RealInnerProductSpace

variable {D γ τ ℓ s a b : ℝ} {ι : Type*}

def singleSource (D γ ℓ τ : ℝ) (e : Dir) (y : Torus) : Residual :=
  ∑ i, ∑ j, componentImpulse D γ ℓ τ e i j y

theorem primarySource_place (D γ Q τ : ℝ) (d : ι → ℝ) (k : ι) (e : Dir) (y : Torus) :
    primarySource D γ Q τ d (place (k,e) y) = singleSource D γ (travelLength Q (d k)) τ e y := rfl

theorem single_tensor (D : ℝ) (hγ : 0 < γ) (hl : 0 < ℓ) (hτ : 0 < τ) (e : Dir) (y : Torus)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) (φ : SpatialTest) :
    singleSource D γ ℓ τ e y φ =
      2*π*primaryRadius γ τ ℓ^3 * ∫ t in Ioc a b, waveAmplitude ℓ τ s t ^ 2 *
        rankPair D (direction e) φ (y + shift D ℓ e ((t-s)/τ)) := by
  let g := fun (i j : Axis) (t : ℝ) => 2*π*primaryRadius γ τ ℓ ^ 3 * waveAmplitude ℓ τ s t ^ 2 *
      dyad e i j * stressEntry D φ i j (y + shift D ℓ e ((t-s)/τ))
  have hi (i j) : Integrable (g i j) (volume.restrict (Ioc a b)) := by
    have hc : Continuous (g i j) := by
      have ht : Continuous (fun t : ℝ => (t-s)/τ) := (continuous_id.sub continuous_const).div_const _
      exact ((continuous_const.mul ((wave_smooth _ _ _).continuous.pow 2)).mul continuous_const).mul
        ((stressEntry_smooth D φ i j).continuous.comp
          (continuous_const.add ((shift_continuous D ℓ e).comp ht)))
    exact hc.integrableOn_Ioc
  have h (i j : Axis) : componentImpulse D γ ℓ τ e i j y φ = ∫ t in Ioc a b, g i j t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      simp [g,wave_outside hτ ℓ ha hb t ht])]
    exact (chosen_mass D hγ hl hτ s e i j (stressEntry D φ i j) y).symm
  simp only [singleSource,LinearMap.sum_apply,h]
  rw [matrixIntegral_sum hi,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [rankPair,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold g dyad
  ring

theorem single_window (D : ℝ) (hγ : 0 < γ) (hl : 0 < ℓ) (hτ : 0 < τ) (e : Dir) (y : Torus)
    (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    singleSource D γ ℓ τ e y =
      windowImpulse (show a ≤ b by linarith) (wave_motion ℓ τ s e 0 (Icc a b))
        (wave_ac ℓ τ s a b) D (primaryRadius γ τ ℓ) y := by
  refine LinearMap.ext fun φ => ?_
  have h₁ : waveAmplitude ℓ τ s a = 0 := wave_zero hτ ℓ ((by linarith : τ/4 ≤ -(a-s)).trans
    (neg_le_abs _))
  have h₂ : waveAmplitude ℓ τ s b = 0 := wave_zero hτ ℓ ((by linarith : τ/4 ≤ b-s).trans
    (le_abs_self _))
  rw [single_tensor D hγ hl hτ e y ha hb,windowImpulse_stress _ _ _ h₁ h₂]
  simp only [wavePath,zero_add,shift]

theorem primaryRadius_pos (hγ : 0 < γ) (hl : 0 < ℓ) (hτ : 0 < τ) :
    0 < primaryRadius γ τ ℓ := Real.rpow_pos_of_pos (by positivity) _

theorem single_bounds (hD : 0 < D) (hγ : 0 < γ) (hl : 0 < ℓ) (hτ : 0 < τ) (e : Dir) (y : Torus) :
    forceNorm (singleSource D γ ℓ τ e y) ≤ ENNReal.ofReal (2*π*γ*τ*primaryVariation) ∧
    stressNorm D (singleSource D γ ℓ τ e y) ≤ ENNReal.ofReal (2*π*γ*ℓ*τ*c₂) := by
  have ha : -τ/4 ≤ 0-τ/4 := by linarith
  have hb : 0+τ/4 ≤ τ/4 := by linarith
  have h₁ : waveAmplitude ℓ τ 0 (-τ/4) = 0 := wave_zero hτ ℓ
    ((by linarith : τ/4 ≤ -(-τ/4-0)).trans (neg_le_abs _))
  have h₂ : waveAmplitude ℓ τ 0 (τ/4) = 0 := wave_zero hτ ℓ
    ((by linarith : τ/4 ≤ τ/4-0).trans (le_abs_self _))
  have hr := (primaryRadius_pos hγ hl hτ).le
  rw [single_window D hγ hl hτ e y ha hb, ← wave_force_window hτ hl hγ ha hb,
    ← wave_stress_cost hτ hl hγ ha hb]
  exact ⟨windowImpulse_force_le _ _ _ hr (direction_norm e) D y,
    windowImpulse_stress_le _ _ _ h₁ h₂ hD hr (direction_norm e) y⟩

theorem primary_bounds (hD : 0 < D) (hγ : 0 < γ) (hτ : 0 < τ) (Q : ℝ)
    {d : ι → ℝ} (hd : ∀ k, 0 < d k) (o : Primary ι) :
    forceNorm (primarySource D γ Q τ d o) ≤ ENNReal.ofReal (2*π*γ*τ*primaryVariation) ∧
    stressNorm D (primarySource D γ Q τ d o) ≤ ENNReal.ofReal (2*π*γ*travel Q*τ*c₂) := by
  rcases o with ⟨⟩ | ⟨⟨k,e⟩,y⟩
  · simp [primarySource,value,forceNorm,stressNorm,dualSize]
  obtain ⟨hf,hs⟩ := single_bounds hD hγ (travelLength_pos Q (hd k)) hτ e y
  refine ⟨hf,hs.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hl := mul_le_of_le_one_right (travel_pos Q).le (min_le_right (d k) 1)
  have hc := c₂_pos
  unfold travelLength
  gcongr

end CriticalNS.Scheme
