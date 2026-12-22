module

public import CriticalNS.Correction.HarmonicLeray
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 只需四个光滑平均量即可闭合局部速度和梯度的物理尺度估计。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace ContDiff Topology

variable {u : Slice} {t D A M R ρ : ℝ} {x : Torus} {C : (Vec → ℝ) → ℝ}

def meanColumn (C : (Vec → ℝ) → ℝ) : Vec :=
  WithLp.toLp 2 (fun j => C (dir (axis j) weight))

def meanScale (C : (Vec → ℝ) → ℝ) (q : ℝ) := C weight + q * ‖meanColumn C‖

theorem gradient_of_means (hD : 0 < D) (ht : 0 < t) (hu : SmoothSlice u)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M)
    (hc : ∀ j, ‖mean (dir (axis j) weight) t u x‖ ≤ C (dir (axis j) weight) * A) :
    D * t * ‖spatialGradient D u x‖ ≤ ‖meanColumn C‖ * A + ‖remainderColumn‖ * (t^2 * M) := by
  let U := A • meanColumn C + (t^2*M) • remainderColumn
  have hU (j : Axis) : t * ‖partialSlice j u x‖ ≤ U j := by
    have hj := norm_direction_le_mean hu ht h (axis j)
    rw [fderiv_wrap_axis hu,wrap_rep] at hj
    refine (hj.trans (add_le_add (hc j) le_rfl)).trans_eq ?_
    simp only [U,meanColumn,remainderColumn,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have he : √(∑ i, (U i)^2) = ‖U‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]
  refine ((gradient_of_coordinate hD ht (fun j => U j) hU).trans
    (he.le.trans (norm_add_le _ _))).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hA,
    Real.norm_of_nonneg (by positivity : 0 ≤ t^2 * M)]
  ring

theorem local_of_means (hD : 0 < D) (hR : 0 ≤ R) (hρ : 0 < ρ) (hu : SmoothSlice u)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : ∀ z, D * flatDist z x < ρ → ‖laplacianSlice u z‖ ≤ D^2 * M)
    (hc : ‖mean weight (ρ/D) u x‖ ≤ C weight * A)
    (hd : ∀ j, ‖mean (dir (axis j) weight) (ρ/D) u x‖ ≤ C (dir (axis j) weight) * A) :
    ‖u x‖ + R * ‖spatialGradient D u x‖ ≤
      meanScale C (R/ρ) * A + remainderScale (R/ρ) * (ρ^2 * M) := by
  have h' : ∀ z, flatDist z x < ρ/D → ‖laplacianSlice u z‖ ≤ D^2 * M :=
    fun z hz => h z ((lt_div_iff₀' hD).mp hz)
  have h₁ := (norm_slice_le_mean hu (div_pos hρ hD) h').trans (add_le_add hc le_rfl)
  have h₂ := mul_le_mul_of_nonneg_left
    (gradient_of_means hD (div_pos hρ hD) hu hA (mul_nonneg (sq_nonneg _) hM) h' hd)
    (by positivity : 0 ≤ R/ρ)
  rw [mul_div_cancel₀ _ hD.ne',← mul_assoc,div_mul_cancel₀ _ hρ.ne'] at h₂
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [meanScale,remainderScale,div_pow]
  field_simp
  ring

theorem local_of_means_all (hD : 0 < D) (hR : 0 ≤ R) (hρ : 0 < ρ) (hu : SmoothSlice u)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : ∀ z, D * flatDist z x < ρ → ‖laplacianSlice u z‖ ≤ D^2 * M)
    (hc : ∀ K : Vec → ℝ, ContDiff ℝ ∞ K → tsupport K ⊆ closedBall 0 1 →
      ‖mean K (ρ/D) u x‖ ≤ C K * A) :
    ‖u x‖ + R * ‖spatialGradient D u x‖ ≤
      meanScale C (R/ρ) * A + remainderScale (R/ρ) * (ρ^2 * M) :=
  local_of_means hD hR hρ hu hA hM h (hc _ weight_smooth weight_tsupport.subset)
    (fun _ => hc _ (contDiff_dir _ weight_smooth) ((tsupport_dir _ _).trans weight_tsupport.subset))
end CriticalNS.HarmonicMean
