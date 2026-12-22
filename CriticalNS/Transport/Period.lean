module

public import CriticalNS.Foundation.Chart
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 用可积函数的格点和定义周期化，逐格换元并保留准确的积分常数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace


def latticeEquiv : Index ≃ lattice.range := Equiv.ofInjective lattice lattice_injective

theorem fundamental : IsAddFundamentalDomain lattice.range cube volume := by
  apply IsAddFundamentalDomain.mk' cube_measurable.nullMeasurableSet
  intro x
  obtain ⟨k,hk,hu⟩ := unique_representative x
  refine ⟨latticeEquiv k, ?_, ?_⟩
  · change lattice k + x ∈ cube
    rw [add_comm]; exact hk
  · intro g hg
    obtain ⟨j,rfl⟩ := latticeEquiv.surjective g
    change lattice j + x ∈ cube at hg
    rw [add_comm] at hg
    exact congrArg latticeEquiv (hu j hg)

theorem unfold_lintegral (f : Vec → ℝ≥0∞) :
    (∫⁻ y, f y) = ∑' k : Index, ∫⁻ x in cube, f (x + lattice k) := by
  let _ : Countable lattice.range := Countable.of_equiv _ latticeEquiv
  rw [fundamental.lintegral_eq_tsum'' f, ← latticeEquiv.tsum_eq]
  exact tsum_congr fun k => by
    change (∫⁻ x in cube, f (lattice k + x)) = _
    simp_rw [add_comm (lattice k)]

variable {F : Type*} [NormedAddCommGroup F] {f : Vec → F}

def periodSum (f : Vec → F) (x : Vec) := ∑' k : Index, f (x + lattice k)
def period (f : Vec → F) (x : Torus) := periodSum f (rep x)

theorem periodSum_shift (f : Vec → F) (x : Vec) (h : Index) :
    periodSum f (x + lattice h) = periodSum f x := by
  unfold periodSum
  rw [← (Equiv.addLeft h).tsum_eq (fun k => f (x + lattice k))]
  exact tsum_congr fun k => by
    change f (x + lattice h + lattice k) = f (x + lattice (h+k))
    rw [map_add, add_assoc]

theorem period_wrap (f : Vec → F) (x : Vec) : period f (wrap x) = periodSum f x :=
  periodic_rep (periodSum_shift f) _

theorem period_lintegral_norm (hf : Integrable f) :
    (∑' k : Index, ∫⁻ x in cube, ‖f (x + lattice k)‖ₑ) ≠ ⊤ := by
  rw [← unfold_lintegral (fun x => ‖f x‖ₑ)]
  exact hf.hasFiniteIntegral.ne

theorem integrable_period [CompleteSpace F] (hf : Integrable f) : Integrable (period f) dx := by
  have hm (k : Index) :
      AEStronglyMeasurable (fun x => f (x + lattice k)) (volume.restrict cube) :=
    (hf.comp_add_right (lattice k)).restrict.aestronglyMeasurable
  refine integrable_rep.mpr ⟨?_, ?_⟩
  · exact AEStronglyMeasurable.tsum hm
  · rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono (g := fun x => ∑' k : Index, ‖f (x + lattice k)‖ₑ)
      (fun x => eNorm_tsum_le_tsum_eNorm)) ?_
    rw [lintegral_tsum (fun k => (hm k).eNorm)]
    exact lt_top_iff_ne_top.mpr (period_lintegral_norm hf)

variable [NormedSpace ℝ F]

theorem unfold_integral (hf : Integrable f) :
    (∫ y, f y) = ∑' k : Index, ∫ x in cube, f (x + lattice k) := by
  let _ : Countable lattice.range := Countable.of_equiv _ latticeEquiv
  rw [fundamental.integral_eq_tsum'' f hf, ← latticeEquiv.tsum_eq]
  exact tsum_congr fun k => by
    change (∫ x in cube, f (lattice k + x)) = _
    simp_rw [add_comm (lattice k)]

theorem integral_period (hf : Integrable f) : (∫ x, period f x ∂dx) = ∫ y, f y := by
  unfold period
  rw [integral_rep, unfold_integral hf]
  exact integral_tsum (fun k => (hf.comp_add_right (lattice k)).restrict.aestronglyMeasurable)
    (period_lintegral_norm hf)

def scaled (a : ℝ) (f : Vec → F) (x : Vec) := f (a⁻¹ • x)

theorem integral_scaled {a : ℝ} (ha : 0 < a) (f : Vec → F) :
    (∫ x, scaled a f x) = a^3 • ∫ y, f y := by
  simpa [Vec, Axis, scaled] using Measure.integral_comp_inv_smul_of_nonneg volume f ha.le

theorem integral_period_scaled {a : ℝ} (ha : 0 < a) (hf : Integrable f) :
    (∫ x, period (scaled a f) x ∂dx) = a^3 • ∫ y, f y :=
  (integral_period (hf.comp_smul (inv_ne_zero ha.ne'))).trans (integral_scaled ha f)


end CriticalNS.Chart
