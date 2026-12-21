module

public import Hexagon.PathTorus
public import Hexagon.WindowPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 填充脉冲保留窗口长度、导数常数和高度常数，先估计实际测度，再代入 r³ = τ²。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Pulse

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Topology Real

variable {a b r τ U H : ℝ} {A : ℝ → ℝ} {X : ℝ → Vec} {ξ : Vec}

theorem path_integrals (hab : a ≤ b) {K : ℝ≥0} (hl : LipschitzWith K A)
    (hb : ∀ t ∈ Ioc a b, |A t| ≤ H) :
    (∫ t in Ioc a b, |deriv A t|) ≤ (b-a) * K ∧
    (∫ t in Ioc a b, A t^2) ≤ (b-a) * H^2 := by
  have : Fact (volume (Ioc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hconst (c : ℝ) : (∫ _ in Ioc a b, c) = (b-a) * c := by
    rw [integral_const,measureReal_restrict_apply_univ,Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
  rw [← hconst,← hconst]
  constructor
  · refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
      (ae_of_all _ fun _ => ?_)
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hl
  · refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb t ht) 2

theorem filler_variation (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hξ : ‖ξ‖ = 1) (ht : 0 < τ) (hr : r^3 = τ^2) (hu : 0 ≤ U)
    (hl : LipschitzWith (U/τ^2).toNNReal A) (hb : ∀ t ∈ Ioc a b, |A t| ≤ H/τ)
    (D : ℝ) (y : Torus) :
    (impulseMeasure hab (orbitPath D y X) A ξ (2*π*r^3)).variation univ ≤
        ENNReal.ofReal (2*π*(b-a)*U) ∧
      (pathStress hab (orbitPath D y X) A ξ (2*π*r^3)).variation univ ≤
        ENNReal.ofReal (2*π*(b-a)*H^2) := by
  have hr' : 0 ≤ r := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (sq_pos_of_neg h) h
    nlinarith
  obtain ⟨hf,hs⟩ := orbitPath_variation hab hX
    hl.lipschitzOnWith.absolutelyContinuousOnInterval hξ hr' D y
  obtain ⟨hc,hd⟩ := path_integrals hab hl hb
  rw [Real.coe_toNNReal _ (by positivity)] at hc
  constructor
  · refine hf.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ 2*π*r^3)).trans_eq ?_))
    rw [hr]
    field_simp
  · refine hs.le.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ 2*π*r^3)).trans_eq ?_))
    rw [hr]
    field_simp

end Hexagon.Pulse
