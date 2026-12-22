module

public import CriticalNS.Correction.HarmonicBump
public import CriticalNS.Transport.PhysicalHeat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 由投影测试核得到一般输入的局部速度和任意方向导数。全局 L¹ 和开球内双旋度分开。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {K : Vec → ℝ} {t D M : ℝ} {x : Torus}

theorem mean_leray_pairing (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hu : SmoothSlice u) (x : Torus) (v : Vec) :
    ⟪v,t^3 • mean K t (leray u) x⟫ = ∫ z, ⟪leray (bump K t x v) z, u z⟫ ∂dx := by
  have hi : Integrable (fun z => profile K t x z • leray u z) dx :=
    ((profile_smooth ht ht' hK hs x).continuous.smul
      (smooth_leray hu).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← integral_profile_smul ht ht' hs,← integral_inner hi,
    integral_inner_leray_self_adjoint (bump_smooth ht ht' hK hs x v) hu]
  simp only [bump,real_inner_smul_left,real_inner_smul_right]

theorem mean_leray_pairing_bound (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hu : SmoothSlice u) (x : Torus) (v : Vec) :
    ‖⟪v,t^3 • mean K t (leray u) x⟫‖ ≤
      projectedCost K * ‖v‖ * ∫ z, ‖u z‖ ∂dx := by
  rw [mean_leray_pairing ht ht' hK hs hu,← integral_const_mul]
  exact norm_integral_le_of_norm_le (hu.integrable.norm.const_mul _) (ae_of_all _ fun z =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_leray_bump ht ht' hK hs x v z) (norm_nonneg _)))

theorem norm_mean_leray (ht : 0 < t) (ht' : t < 1/2) (hK : ContDiff ℝ ∞ K)
    (hs : tsupport K ⊆ closedBall 0 1) (hu : SmoothSlice u) (x : Torus) :
    ‖mean K t (leray u) x‖ ≤ projectedCost K * ((∫ z, ‖u z‖ ∂dx) / t^3) := by
  have ht3 := pow_pos ht 3
  let v := t^3 • mean K t (leray u) x
  have hb : ‖v‖ ≤ projectedCost K * ∫ z, ‖u z‖ ∂dx := by
    rcases (norm_nonneg v).eq_or_lt with he | hv
    · rw [← he]
      exact mul_nonneg (projectedCost_nonneg hK hs) (integral_nonneg fun _ => norm_nonneg _)
    have h := mean_leray_pairing_bound ht ht' hK hs hu x v
    change ‖⟪v,v⟫‖ ≤ _ at h
    rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq,mul_comm (projectedCost K),
      mul_assoc] at h
    exact (mul_le_mul_iff_right₀ hv).mp h
  rw [← mul_div_assoc,le_div_iff₀ ht3,mul_comm]
  simpa only [v,norm_smul,Real.norm_of_nonneg ht3.le] using hb

theorem norm_leray_local (ht : 0 < t) (ht' : t < 1/2) (hu : SmoothSlice u)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) :
    ‖leray u x‖ ≤ projectedCost weight * ((∫ z, ‖u z‖ ∂dx) / t^3) +
      mass potential / 2 * (t^2 * M) := by
  refine (norm_slice_le_mean (smooth_leray hu) ht h).trans (add_le_add
    (norm_mean_leray ht ht' weight_smooth weight_tsupport.subset hu x) ?_)
  exact le_of_eq (by ring)

theorem direction_leray_local (ht : 0 < t) (ht' : t < 1/2) (hu : SmoothSlice u)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) (v : Vec) :
    t * ‖fderiv ℝ (leray u ∘ wrap) (rep x) v‖ ≤
      projectedCost (dir v weight) * ((∫ z, ‖u z‖ ∂dx) / t^3) +
      mass (dir v potential) * (t^2 * M) := by
  refine (norm_direction_le_mean (smooth_leray hu) ht h v).trans (add_le_add
    (norm_mean_leray ht ht' (contDiff_dir v weight_smooth)
      ((tsupport_dir _ _).trans weight_tsupport.subset) hu x) ?_)
  exact le_of_eq (by ring)

def projectionColumn : Vec := WithLp.toLp 2 (fun j => projectedCost (dir (axis j) weight))

def remainderColumn : Vec := WithLp.toLp 2 (fun j => mass (dir (axis j) potential))

theorem gradient_leray_local_raw (hD : 0 < D) (ht : 0 < t) (ht' : t < 1/2)
    (hu : SmoothSlice u) (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) :
    D * t * ‖spatialGradient D (leray u) x‖ ≤
      ‖((∫ z, ‖u z‖ ∂dx) / t^3) • projectionColumn + (t^2 * M) • remainderColumn‖ := by
  let C := ((∫ z, ‖u z‖ ∂dx) / t^3) • projectionColumn + (t^2 * M) • remainderColumn
  refine (gradient_of_coordinate hD ht (fun j => C j) ?_).trans_eq ?_
  · intro j
    have hj := direction_leray_local ht ht' hu h (axis j)
    rw [fderiv_wrap_axis (smooth_leray hu),wrap_rep] at hj
    exact hj.trans_eq (by
      simp only [C,projectionColumn,remainderColumn,PiLp.add_apply,PiLp.smul_apply,
        smul_eq_mul]
      ring)
  · change √(∑ i, (C i)^2) = ‖C‖
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]

theorem gradient_leray_local (hD : 0 < D) (ht : 0 < t) (ht' : t < 1/2)
    (hu : SmoothSlice u) (hM : 0 ≤ M)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) :
    D * t * ‖spatialGradient D (leray u) x‖ ≤
      ‖projectionColumn‖ * ((∫ z, ‖u z‖ ∂dx) / t^3) + ‖remainderColumn‖ * (t^2 * M) := by
  refine ((gradient_leray_local_raw hD ht ht' hu h).trans (norm_add_le _ _)).trans_eq ?_
  have hi : 0 ≤ ∫ z, ‖u z‖ ∂dx := integral_nonneg fun _ => norm_nonneg _
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ _ / t^3),
    Real.norm_of_nonneg (by positivity : 0 ≤ t^2 * M)]
  ring

def projectionScale (b : ℝ) := projectedCost weight + b * ‖projectionColumn‖

def remainderScale (b : ℝ) := mass potential / 2 + b * ‖remainderColumn‖

theorem projectionScale_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ projectionScale b :=
  add_nonneg (projectedCost_nonneg weight_smooth weight_tsupport.subset)
    (mul_nonneg hb (norm_nonneg _))

theorem remainderScale_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ remainderScale b :=
  add_nonneg (div_nonneg (mass_nonneg _) (by norm_num)) (mul_nonneg hb (norm_nonneg _))

theorem leray_local_scaled {R : ℝ} (hD : 0 < D) (hR : 0 ≤ R)
    (ht : 0 < t) (ht' : t < 1/2) (hu : SmoothSlice u) (hM : 0 ≤ M)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice (leray u) z‖ ≤ M) :
    ‖leray u x‖ + R * ‖spatialGradient D (leray u) x‖ ≤
      projectionScale (R/(D*t)) * ((∫ z, ‖u z‖ ∂dx) / t^3) +
      remainderScale (R/(D*t)) * (t^2 * M) := by
  have h₁ := norm_leray_local ht ht' hu h
  have h₂ := mul_le_mul_of_nonneg_left (gradient_leray_local hD ht ht' hu hM h)
    (by positivity : 0 ≤ R/(D*t))
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at h₂
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold projectionScale remainderScale
  ring

theorem leray_local_physical {R ρ : ℝ} (hD : 0 < D) (hR : 0 ≤ R)
    (hρ : 0 < ρ) (hρ' : ρ/D < 1/2) (hu : SmoothSlice u) (hM : 0 ≤ M)
    (h : ∀ z, D * flatDist z x < ρ → ‖laplacianSlice (leray u) z‖ ≤ D^2 * M) :
    ‖leray u x‖ + R * ‖spatialGradient D (leray u) x‖ ≤
      projectionScale (R/ρ) * (physicalL1 D u / ρ^3) + remainderScale (R/ρ) * (ρ^2 * M) := by
  have he := leray_local_scaled hD hR (div_pos hρ hD) hρ' hu
    (mul_nonneg (sq_nonneg D) hM) (fun z hz => h z ((lt_div_iff₀' hD).mp hz))
  rw [mul_div_cancel₀ _ hD.ne'] at he
  refine he.trans_eq ?_
  unfold physicalL1
  rw [div_pow,div_pow]
  field_simp
end CriticalNS.HarmonicMean
