module

public import CriticalNS.Correction.BogovskiiRate
import CriticalNS.Correction.HarmonicScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 导数核的总积分为零。在单位半径处沿有界光滑路径微分总质量，
再利用缩放，得到所有正半径的结论。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set MeasureTheory Metric
open scoped ContDiff

theorem density_path_smooth {R : ℝ → ℝ} (hR : ∀ s, 0 < R s) (hc : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (fun p : ℝ × Vec => density (hR p.1) p.2) := by
  have he : (fun p : ℝ × Vec => density (hR p.1) p.2) =
      fun p => ((R p.1)^3)⁻¹ * density zero_lt_one ((R p.1)⁻¹ • p.2) :=
    funext fun p => density_rescale (hR p.1) p.2
  rw [he]
  have hi : ContDiff ℝ ∞ (fun p : ℝ × Vec => R p.1) := hc.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : ℝ × Vec => (R p.1)⁻¹ • p.2) :=
    (hi.inv (fun p => (hR p.1).ne')).smul contDiff_snd
  exact ((hi.pow 3).inv (fun p => pow_ne_zero _ (hR p.1).ne')).mul
    ((density_smooth zero_lt_one).comp hu)

theorem integral_rateProfile : (∫ x, rateProfile x) = 0 := by
  let R := fun t : ℝ => 1 + t / (1+t^2)
  have hR (s : ℝ) : 0 < R s := by
    rw [show R s = (1+s^2+s)/(1+s^2) by unfold R; field_simp]
    exact div_pos (by nlinarith [sq_nonneg (s+1/2)]) (by positivity)
  have hR' (s : ℝ) : R s ≤ 2 := by
    unfold R
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (s-1/2)]
  have hc : ContDiff ℝ ∞ R := contDiff_const.add
    (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) (fun s => by
      change 1+s^2 ≠ (0:ℝ)
      positivity))
  have ht : HasDerivAt R 1 0 := by
    have h := hasDerivAt_id' (0:ℝ)
    refine ((h.div ((h.pow 2).const_add 1) (by norm_num)).const_add 1).congr_deriv ?_
    norm_num
  have hp := HarmonicMean.scale_deriv_compact (A:=fun s x => density (hR s) x)
    (B:=rateProfile) (t:=0) (density_path_smooth hR hc) (by
      intro s y hy
      apply image_eq_zero_of_notMem_tsupport
      rw [density_tsupport,mem_closedBall,dist_zero_right]
      linarith [hR' s]) (fun x => by
        refine (density_hasDerivAt hR ht x).congr_deriv ?_
        simp [densityRate,R])
  simp_rw [density_unit] at hp
  exact hp.unique (hasDerivAt_const _ _)

theorem integral_densityRate {r : ℝ} (hr : 0 < r) : (∫ x, densityRate hr x) = 0 := by
  unfold densityRate
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume rateProfile hr.le,
    integral_rateProfile,smul_zero,mul_zero]
end CriticalNS.Bogovskii
