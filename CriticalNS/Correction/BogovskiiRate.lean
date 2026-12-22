module

public import CriticalNS.Vortex.BogovskiiDirections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 归一化线段密度对半径的对数导数。抽出 R'/R，余核与原密度同尺度。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set MeasureTheory Metric
open scoped ContDiff

variable {r r₀ t d : ℝ} {R : ℝ → ℝ}

def rateProfile (x : Vec) : ℝ :=
  -3 * density zero_lt_one x - fderiv ℝ (density zero_lt_one) x x

def densityRate (_hr : 0 < r) (x : Vec) : ℝ := (r^3)⁻¹ * rateProfile (r⁻¹ • x)

theorem rateProfile_smooth : ContDiff ℝ ∞ rateProfile :=
  (contDiff_const.mul (density_smooth zero_lt_one)).sub
    (((density_smooth zero_lt_one).fderiv_right (by simp)).clm_apply contDiff_id)

theorem densityRate_smooth (hr : 0 < r) : ContDiff ℝ ∞ (densityRate hr) :=
  contDiff_const.mul (rateProfile_smooth.comp (contDiff_id.const_smul r⁻¹))

theorem rateProfile_outside (x : Vec) (hx : (1:ℝ)/16 < ‖x‖) : rateProfile x = 0 := by
  have hs : x ∉ tsupport (density zero_lt_one) := by
    rw [density_tsupport,mem_closedBall,dist_zero_right]
    exact hx.not_ge
  rw [rateProfile,image_eq_zero_of_notMem_tsupport hs,fderiv_of_notMem_tsupport ℝ hs,
    zero_apply,mul_zero,sub_zero]

theorem densityRate_outside (hr : 0 < r) (x : Vec) (hx : r/16 < ‖x‖) : densityRate hr x = 0 := by
  rw [densityRate,rateProfile_outside,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),inv_mul_eq_div,lt_div_iff₀ hr]
  exact (show (1:ℝ)/16*r = r/16 by ring).trans_lt hx

theorem densityRate_tsupport (hr : 0 < r) : tsupport (densityRate hr) ⊆ closedBall 0 (r/16) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (densityRate_outside hr x h))

theorem densityRate_compact (hr : 0 < r) : HasCompactSupport (densityRate hr) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r/16))
    ((subset_tsupport _).trans (densityRate_tsupport hr))

theorem rateProfile_compact : HasCompactSupport rateProfile := by
  have he : densityRate zero_lt_one = rateProfile := by
    ext x
    simp [densityRate]
  exact he ▸ densityRate_compact zero_lt_one

def densityRateTop := sSup (range fun x => |rateProfile x|)

theorem rateProfile_le (x : Vec) : |rateProfile x| ≤ densityRateTop := by
  have h : IsCompact (range fun x => |rateProfile x|) :=
    (rateProfile_compact.comp_left (g := fun z => |z|) abs_zero).isCompact_range
      rateProfile_smooth.continuous.abs
  exact le_csSup h.bddAbove ⟨x,rfl⟩

theorem densityRateTop_nonneg : 0 ≤ densityRateTop :=
  (abs_nonneg _).trans (rateProfile_le 0)

theorem densityRate_bound (h₀ : 0 < r₀) (hr : 0 < r) (hle : r₀ ≤ r) (x : Vec) :
    |densityRate hr x| ≤ (r₀^3)⁻¹ * densityRateTop := by
  rw [densityRate,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r^3)⁻¹)]
  exact mul_le_mul (inv_anti₀ (by positivity : 0 < r₀^3) (pow_le_pow_left₀ h₀.le hle 3))
    (rateProfile_le _) (abs_nonneg _) (by positivity)

theorem densityRate_continuous (hR : ∀ s, 0 < R s) (hc : Continuous R) :
    Continuous (fun p : ℝ × Vec => densityRate (hR p.1) p.2) := by
  have h := hc.comp (@continuous_fst ℝ Vec _ _)
  exact ((h.pow 3).inv₀ (fun p => pow_ne_zero _ (hR p.1).ne')).mul
    (rateProfile_smooth.continuous.comp ((h.inv₀ (fun p => (hR p.1).ne')).smul continuous_snd))

theorem density_hasDerivAt (hR : ∀ s, 0 < R s) (ht : HasDerivAt R d t) (x : Vec) :
    HasDerivAt (fun s => density (hR s) x) ((d / R t) * densityRate (hR t) x) t := by
  have hp := hR t
  rw [show (fun s => density (hR s) x) =
      fun s => (R s ^ 3)⁻¹ * density zero_lt_one ((R s)⁻¹ • x) from
    funext fun s => density_rescale (hR s) x]
  have hi := ((ht.pow 3).inv (pow_ne_zero _ hp.ne'))
  have hu := ((ht.inv hp.ne').smul_const x)
  have hf := (((density_smooth zero_lt_one).differentiable (by simp))
    ((R t)⁻¹ • x)).hasFDerivAt.comp_hasDerivAt t hu
  refine (hi.mul hf).congr_deriv ?_
  simp only [Function.comp_apply,densityRate,rateProfile,map_smul,smul_eq_mul,Nat.cast_ofNat,Pi.inv_apply,Pi.pow_apply]
  field_simp
  ring
end CriticalNS.Bogovskii
