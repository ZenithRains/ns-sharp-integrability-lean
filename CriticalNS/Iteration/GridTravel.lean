module

public import CriticalNS.Iteration.LayerSources
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从实际时间格的单元锚点到理想脉冲路径。保留全窗长度 4τ/3 与振幅上界的乘积。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

variable {i : GridIndex J}

theorem physical_center_le (hD : 0 < D) (x : Vec) :
    D * flatDist (scaledWrap D⁻¹ x) 0 ≤ ‖x‖ := by
  have h := flatDist_scaledWrap_le (inv_pos.mpr hD) x 0
  have h₀ : scaledWrap D⁻¹ 0 = 0 := by rw [scaledWrap,smul_zero,wrap_zero]
  rw [h₀,dist_zero_right] at h
  exact (mul_le_mul_of_nonneg_left h hD.le).trans_eq (mul_inv_cancel_left₀ hD.ne' _)

theorem gridBase_radial (z : ↥J → OptionSpace ι) (i : GridIndex J) :
    flatDist (gridBase z i) 0 ≤ flatDist (anchor (z i.1).1) 0 := by
  unfold gridBase
  split
  · rw [flatDist_self]
    exact flatDist_nonneg _ _
  exact le_rfl

theorem gridCenter_start_norm (hD : 0 < D) (hb : 0 < b) (Q : ℝ) (d : ι → ℝ)
    (m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι) (i : GridIndex J) :
    ‖gridCenter D Q d b m e G z i (gridStart b i)‖ = D * flatDist (gridBase z i) 0 := by
  rw [gridCenter,gridPath_initial hb,add_zero,norm_smul,Real.norm_of_nonneg hD.le,
    ← rep_dist,sub_zero]

theorem gridCenter_travel (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (ht : t ∈ gridWindow b i) (D : ℝ) :
    dist (gridCenter D Q d b m e G z i t) (gridCenter D Q d b m e G z i (gridStart b i)) ≤
      4*gridHeight Q/3 := by
  have ht₀ := gridEdge_order hb i
  have hs : gridStart b i ∈ wide b i.1 := left_mem_Icc.mpr ht₀
  have hu := (gridCenter_motion hA D).speed_bound (U := gridHeight Q / τ b)
    (fun s _ => by rw [gridDir_norm, mul_one]; exact gridAmplitude_height hb hd hm hG) t ht _ hs
  have hp := τ_pos hb
  exact (hu.trans (mul_le_mul_of_nonneg_left (wide_diam _ t ht _ hs)
    (div_nonneg (gridHeight_pos Q).le hp.le))).trans_eq (by field_simp)

theorem gridCenter_norm (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (ht : t ∈ gridWindow b i) :
    ‖gridCenter D Q d b m e G z i t‖ ≤
      D * flatDist (anchor (z i.1).1) 0 + 4*gridHeight Q/3 := by
  have h := gridCenter_travel hb hd hm hG hA ht D
  have h₁ := norm_sub_norm_le (gridCenter D Q d b m e G z i t)
    (gridCenter D Q d b m e G z i (gridStart b i))
  rw [gridCenter_start_norm hD hb] at h₁
  rw [dist_eq_norm] at h
  linarith only [h₁,h,mul_le_mul_of_nonneg_left (gridBase_radial z i) hD.le]


theorem gridPoint_travel (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (ht : t ∈ gridWindow b i) :
    D * flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t)) 0 ≤
      D * flatDist (anchor (z i.1).1) 0 + 4*gridHeight Q/3 :=
  (physical_center_le hD _).trans (gridCenter_norm hD hb hd hm hG hA ht)

theorem gridActual_travel {y : Vec} {M : ℝ}
    (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (hX : CenterMotion D⁻¹ (gridWindow b i) V (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hi : X i (gridStart b i) = gridCenter D Q d b m e G z i (gridStart b i) + y)
    (hv : ∀ u ∈ gridWindow b i, ‖V u (scaledWrap D⁻¹ (X i u))‖ ≤ M)
    (ht : t ∈ gridWindow b i) :
    D * flatDist (scaledWrap D⁻¹ (X i t)) 0 ≤
      D * flatDist (anchor (z i.1).1) 0 + 4*gridHeight Q/3 + ‖y‖ + M*(t-gridStart b i) := by
  refine (physical_center_le hD _).trans ?_
  exact (hX.radius (gridCenter_motion hA D) hi hv ht).trans
    (add_le_add (add_le_add (gridCenter_norm hD hb hd hm hG hA ht) le_rfl) le_rfl)


end CriticalNS.Scheme
