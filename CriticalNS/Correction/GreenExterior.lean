module

public import CriticalNS.Correction.GreenField
public import CriticalNS.Correction.HarmonicDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 远离新脉冲中心时，在无输入球上用投影测试函数控制速度。源的范数积分精确等于质量，常数对平滑尺度一致。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Chart Bogovskii CriticalNS.Fourier HarmonicMean Metric
open scoped Real

variable {a : ℝ} {K : Kernel} {ξ x : Vec}

theorem norm_average_input (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) :
    ‖average K (input ξ) x‖ = average K k x := by
  have hp : 0 ≤ average K k x :=
    integral_nonneg fun y => mul_nonneg (K.nonneg_normed y) (k_nonneg _)
  have he : average K (input ξ) x = average K k x • ξ := by
    rw [average_eq,average_eq,← integral_smul_const]
    exact integral_congr_ae <| ae_of_all _ fun y => (smul_assoc _ _ _).symm
  rw [he,norm_smul,hξ,mul_one,Real.norm_of_nonneg hp]

theorem integral_norm_periodInput (ha : 0 < a) (hk : a*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) : (∫ x, ‖periodInput a K ξ x‖ ∂dx) = a^3 * (2*π) := by
  have hs : tsupport (average K (input ξ)) ⊆ closedBall 0 (1+K.rOut) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_ge (fun h => hy (average_input_support ξ K h))
  rw [periodInput,averaged,integral_norm_period_scaled ha hk hs
    (average_isIntegrable K (input_integrable ξ))]
  simp_rw [norm_average_input hξ,integral_average K k_integrable,integral_k]

theorem periodVelocity_exterior (ha : 0 < a) (hk : a*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) {z : Torus} {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (hz : a*(1+K.rOut)+r ≤ flatDist z 0) :
    ‖periodVelocity a K ξ z‖ ≤ projectedCost weight * (a^3*(2*π)/r^3) := by
  have hu := smooth_periodInput ha (show a*K.rOut < 1/2 by linarith) ξ
  have hv : ∀ y, flatDist y z < r → periodInput a K ξ y = 0 := by
    intro y hy
    apply periodInput_zero ha K ξ
    rw [flatDist_comm] at hy
    linarith [flatDist_triangle z y 0]
  have hh := laplacian_leray_vanish hu hv
  refine (norm_leray_local (x := z) hr hr' hu (M := 0)
    (fun y hy => by rw [hh y hy,norm_zero])).trans_eq ?_
  rw [integral_norm_periodInput ha hk hξ,mul_zero,mul_zero,add_zero]

theorem center_exterior (ha : 0 < a) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    {s : ℝ} (hs : 0 < s) (hx : s ≤ ‖x‖) :
    ‖average K (V ξ) (a⁻¹ • x)‖ ≤ 48 * a^3 / s^3 := by
  have hb := norm_le_R (a⁻¹ • x)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha] at hb
  refine (average_V_decay hξ hK _).trans ?_
  rw [div_le_div_iff₀ (pow_pos (R_pos _) _) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (hx.trans hb) 3) (by norm_num)

def exteriorCost := projectedCost weight * (2*π/(1/100:ℝ)^3) + 48/(1/32:ℝ)^3

theorem exteriorCost_nonneg : 0 ≤ exteriorCost := by
  have h := projectedCost_nonneg weight_smooth weight_tsupport.subset
  unfold exteriorCost
  positivity

theorem defect_exterior (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (hx : inside x) (hx' : 1/32 ≤ ‖x‖) (i : Axis) :
    ‖defect a K ξ i x‖ ≤ exteriorCost * a^3 := by
  have hk : a*(1+K.rOut) ≤ 1/50 := by nlinarith
  have hz : 1/32 ≤ flatDist (wrap x) 0 := le_of_not_gt fun h =>
    (not_lt_of_ge hx') (near_wrap hx (by norm_num) h)
  have hw := periodVelocity_exterior ha (lt_of_le_of_lt hk (by norm_num)) hξ
    (show (0:ℝ) < 1/100 by norm_num) (by norm_num) (z := wrap x) (by linarith)
  have hv := center_exterior ha hK hξ (by norm_num) hx'
  change ‖periodVelocity a K ξ (wrap x) i - average K (component ξ i) (a⁻¹ • x)‖ ≤ _
  rw [component_average]
  refine (norm_sub_le _ _).trans ((add_le_add ((PiLp.norm_apply_le _ _).trans hw)
    ((PiLp.norm_apply_le _ _).trans hv)).trans_eq ?_)
  unfold exteriorCost
  ring


end CriticalNS.Hill
