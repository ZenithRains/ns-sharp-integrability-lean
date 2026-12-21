module

public import Hexagon.PositiveLemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# 欧氏慢变正核的真实周期化

可积性保证至少一个格点和收敛，慢变比较再将收敛传到每个点。
同一比较给出周期核连续性，可由连续测试恢复与有限谱核的逐点等式。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped.EuclideanEnvelope

open MeasureTheory Set Filter Hexagon.Fourier Chart
open scoped Topology Real

variable {W : Vec → ℝ} {h c R : ℝ} {p : ℕ}

theorem mass_pos (hw : EuclideanEnvelope W p c R) : 0 < ∫ z, W z := by
  rw [integral_pos_iff_support_of_nonneg hw.nonneg hw.integrable]
  have he : Function.support W = univ := eq_univ_of_forall fun z =>
    ((div_pos hw.pos (by positivity)).trans_le (hw.lower z)).ne'
  rw [he]
  exact isOpen_univ.measure_pos _ univ_nonempty

theorem lattice_compare (hw : EuclideanEnvelope W p c R) (hh : 0 < h)
    (x y : Vec) (k : Index) :
    scaled h W (y + lattice k) ≤
      (1 + ‖x-y‖/h)^p * scaled h W (x + lattice k) := by
  have he := hw.slow (h⁻¹ • (x+lattice k)) (h⁻¹ • (x-y))
  rw [← smul_sub,show x+lattice k-(x-y) = y + lattice k by abel,
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,← div_eq_inv_mul] at he
  exact he

theorem lattice_summable (hw : EuclideanEnvelope W p c R) (hh : 0 < h)
    (x : Vec) : Summable (fun k => scaled h W (x + lattice k)) := by
  have hm : 0 < ∫ y, period (scaled h W) y ∂dx := by
    rw [integral_period_scaled hh hw.integrable,smul_eq_mul]
    exact mul_pos (by positivity) hw.mass_pos
  by_contra hn
  refine hm.ne' (integral_eq_zero_of_ae (ae_of_all _ fun y => ?_))
  refine tsum_eq_zero_of_not_summable fun hs => hn ?_
  exact Summable.of_nonneg_of_le (fun _ => hw.nonneg _) (hw.lattice_compare hh (rep y) x)
    (hs.mul_left _)

theorem period_slow (hw : EuclideanEnvelope W p c R) (hh : 0 < h)
    (x y : Torus) :
    period (scaled h W) y ≤ (1 + flatDist x y / h)^p * period (scaled h W) x := by
  let z := rep x - rep (x-y)
  have hz : wrap z = y := by simp [z,wrap_sub,wrap_rep]
  have he : ‖rep x-z‖ = flatDist x y := by rw [show rep x - z = rep (x-y) by unfold z; abel,rep_dist]
  rw [← hz,period_wrap,hz,← he,period,periodSum,periodSum,← tsum_mul_left]
  exact (hw.lattice_summable hh z).tsum_le_tsum (hw.lattice_compare hh _ _)
    ((hw.lattice_summable hh (rep x)).mul_left _)

theorem period_continuous (hw : EuclideanEnvelope W p c R) (hh : 0 < h) :
    Continuous (period (scaled h W)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := period (scaled h W)
  let M := fun y => (1 + flatDist y x / h)^p
  have hc : Continuous M := (continuous_const.add ((continuous_flatDist x).div_const h)).pow _
  have h₁ : M x = 1 := by simp [M,flatDist_self]
  have ht : Tendsto M (𝓝 x) (𝓝 1) := by
    simpa only [h₁] using (hc.tendsto x)
  have hlo : Tendsto (fun y => S x / M y) (𝓝 x) (𝓝 (S x)) := by
    simpa only [div_one] using! (tendsto_const_nhds (x := S x)).div ht one_ne_zero
  have hup : Tendsto (fun y => M y * S x) (𝓝 x) (𝓝 (S x)) := by
    simpa only [one_mul] using ht.mul_const (S x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun y => ?_) (fun y => ?_)
  · have hm : 0 < M y := by
      unfold M flatDist
      positivity
    exact (div_le_iff₀' hm).mpr (hw.period_slow hh y x)
  simpa only [M,flatDist_comm y x] using hw.period_slow hh x y

theorem period_test (hw : EuclideanEnvelope W p c R) (hh : 0 < h)
    {f : Torus → ℝ} (hf : Continuous f) :
    (∫ x, period (scaled h W) x * f x ∂dx) =
      h^3 * ∫ y, W y * f (wrap (h • y)) := by
  let G := fun y => W y * f (wrap (h • y))
  have hi : Integrable G := integrable_wrapped_test hw.integrable h hf
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (integral_period_scaled hh hi)
  simp only [period,periodSum,scaled,smul_inv_smul₀ hh.ne',wrap_shift,wrap_rep,tsum_mul_right]

theorem period_kernel (hw : EuclideanEnvelope W p c R) (hh : 0 < h) (x : Torus) :
    kernel (envelopeSymbol W h) x = (h^3)⁻¹ * period (scaled h W) x := by
  have hm := hw.finite hh
  have hc : Continuous (fun x => (h^3)⁻¹ * period (scaled h W) x) :=
    continuous_const.mul (hw.period_continuous hh)
  have he (f : Torus → ℝ) (hf : Continuous f) :
      (∫ x, kernel (envelopeSymbol W h) x * f x ∂dx) =
        ∫ x, (h^3)⁻¹ * period (scaled h W) x * f x ∂dx := by
    simp only [mul_assoc]
    rw [integral_const_mul,hw.period_test hh hf,inv_mul_cancel_left₀ (by positivity : h^3 ≠ 0)]
    exact hm.real_transfer hw.integrable (fun _ => rfl) hf
  exact le_antisymm (le_of_continuous_tests hm.smooth_kernel.continuous hc
    (fun f hf _ => (he f hf).le) x) (le_of_continuous_tests hc hm.smooth_kernel.continuous
    (fun f hf _ => (he f hf).ge) x)

end Hexagon.Damped.EuclideanEnvelope

namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Damped
open scoped Topology Real

variable {D d : ℝ} {H : TensorField}

def physicalKernel (D d : ℝ) (x : Torus) :=
  (d^3)⁻¹ * period (scaled (d/D) positiveKernel) x

theorem physicalKernel_eq (hD : 0 < D) (hd : 0 < d) (x : Torus) :
    physicalKernel D d x = (D^3)⁻¹ * kernel (positiveSymbol (d/D)) x := by
  rw [physicalKernel,positiveSymbol,actual_kernel.period_kernel (div_pos hd hD)]
  field_simp

theorem physicalKernel_lattice (hD : 0 < D) (d : ℝ) (x : Vec) :
    physicalKernel D d (wrap (D⁻¹ • x)) =
      ∑' k, (d^3)⁻¹ * positiveKernel (d⁻¹ • (x + D • lattice k)) := by
  rw [physicalKernel,period_wrap,periodSum,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [scaled,smul_add,smul_smul,smul_add,smul_smul,
    inv_div,div_eq_mul_inv,mul_comm D,mul_inv_cancel_right₀ hD.ne']

theorem physicalKernel_summable (hD : 0 < D) (hd : 0 < d) (x : Vec) :
    Summable (fun k => (d^3)⁻¹ * positiveKernel (d⁻¹ • (x + D • lattice k))) := by
  have h := (actual_kernel.lattice_summable (div_pos hd hD) (D⁻¹ • x)).mul_left (d^3)⁻¹
  refine h.congr fun k => ?_
  rw [scaled,smul_add,smul_smul,smul_add,smul_smul,
    inv_div,div_eq_mul_inv,mul_comm D,mul_inv_cancel_right₀ hD.ne']

theorem physicalKernel_nonneg (hD : 0 < D) (hd : 0 < d) (x : Torus) :
    0 ≤ physicalKernel D d x := by
  rw [physicalKernel_eq hD hd]
  exact mul_nonneg (by positivity) (actual_kernel.kernel_nonneg (div_pos hd hD) x)

theorem physicalKernel_mass (hD : 0 < D) (hd : 0 < d) :
    (∫ x, physicalKernel D d x ∂boxVolume D⁻¹) = ∫ z, positiveKernel z := by
  simp only [integral_boxVolume (inv_pos.mpr hD),physicalKernel_eq hD hd,positiveSymbol,
    integral_const_mul,inv_pow,inv_inv,mul_inv_cancel_left₀ (by positivity : D^3 ≠ 0)]
  exact actual_kernel.kernel_mass (div_pos hd hD)

theorem physical_positiveAverage (hD : 0 < D) (hd : 0 < d)
    (hH : Integrable (tensorValue H) dx) (x : Torus) :
    positiveAverage (d/D) H x =
      ∫ y, physicalKernel D d (x-y) * ‖tensorValue H y‖ ∂boxVolume D⁻¹ := by
  have hh := div_pos hd hD
  rw [positiveAverage,positiveSymbol,(actual_kernel.finite hh).scalar_eq_integral hH.norm,
    integral_boxVolume (inv_pos.mpr hD),inv_pow,inv_inv,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [physicalKernel_eq hD hd,positiveSymbol,mul_assoc,mul_inv_cancel_left₀ (by positivity : D^3 ≠ 0)]

end Hexagon.Positive
