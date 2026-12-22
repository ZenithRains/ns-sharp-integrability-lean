module

public import CriticalNS.Correction.CellIdeal
public import CriticalNS.Correction.UnitResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 以光滑无散测试定义格平均。平均力、应力及空间局域化仅需在该时间格上
逐测试可积，不要求对分布空间作 Bochner 积分。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open scoped ENNReal
variable {τ s U : ℝ} {F : ℝ → Residual}

def CellIntegrable (τ s : ℝ) (F : ℝ → Residual) : Prop :=
  ∀ φ : SpatialTest, IntegrableOn (fun t => F t φ) (cell τ s)

theorem cell_integrable (hU : 0 ≤ U)
    (hm : ∀ φ, AEStronglyMeasurable (fun t => F t φ) volume)
    (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal U) (τ s : ℝ) : CellIntegrable τ s F := by
  intro φ
  apply IntegrableOn.of_bound (by simp [cell]) (hm φ).restrict (U * ‖forceTest φ‖)
  filter_upwards [ae_restrict_of_ae hf] with t ht
  rw [Real.norm_eq_abs]
  exact dualSize_bound hU ht φ

theorem cell_volume (ht : 0 ≤ τ) (s : ℝ) : volume.real (cell τ s) = τ := by
  rw [cell,Real.volume_real_Ioc,show s+τ/2-(s-τ/2) = τ by ring,max_eq_left ht]

def cellMean (h : CellIntegrable τ s F) : Residual where
  toFun φ := τ⁻¹ * ∫ t in cell τ s, F t φ
  map_add' φ ψ := by simp only [map_add, integral_add (h φ) (h ψ), mul_add]
  map_smul' c φ := by
    simp only [map_smul,smul_eq_mul,integral_const_mul,RingHom.id_apply]
    ring

theorem cellMean_apply (h : CellIntegrable τ s F) (φ : SpatialTest) :
    cellMean h φ = τ⁻¹ * ∫ t in cell τ s, F t φ := rfl

theorem cellMean_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J : SpatialTest →ₗ[ℝ] X} (ht : 0 < τ) (h : CellIntegrable τ s F)
    (hU : 0 ≤ U) (hb : ∀ᵐ t ∂volume.restrict (cell τ s), dualSize J (F t) ≤ ENNReal.ofReal U) :
    dualSize J (cellMean h) ≤ ENNReal.ofReal U := by
  refine (dualSize_le_iff hU).mpr fun φ hφ => ?_
  have hm : ∀ᵐ t ∂volume.restrict (cell τ s), ‖F t φ‖ ≤ U := by
    simp only [Real.norm_eq_abs]
    exact hb.mono fun t h => (dualSize_le_iff hU).mp h φ hφ
  rw [cellMean_apply,abs_mul,abs_of_pos (inv_pos.mpr ht),← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const_ae
    (by simp [cell]) hm) (inv_pos.mpr ht).le).trans_eq ?_
  rw [cell_volume ht.le]
  field_simp

theorem cellMean_zero (h : CellIntegrable τ s F)
    (hz : ∀ᵐ t ∂volume.restrict (cell τ s), F t = 0) : cellMean h = 0 := by
  ext φ
  rw [cellMean_apply,integral_eq_zero_of_ae (hz.mono fun t he => by rw [he];rfl),mul_zero]
  rfl

theorem cellMean_equivariant (h : CellIntegrable τ s F)
    (he : ∀ᵐ t ∂volume.restrict (cell τ s), EquivariantResidual (F t)) :
    EquivariantResidual (cellMean h) := by
  intro g
  ext φ
  rw [pushResidual_apply,cellMean_apply,cellMean_apply]
  exact congrArg _ (integral_congr_ae (he.mono fun t h => DFunLike.congr_fun (h g) φ))

theorem cellMean_agree {r : ℝ} (h : CellIntegrable τ s F)
    (ha : ∀ᵐ t ∂volume.restrict (cell τ s), ∀ φ ψ : SpatialTest,
      (∀ x, flatDist x 0 ≤ r → φ.val x = ψ.val x) → F t φ = F t ψ)
    (φ ψ : SpatialTest) (hφ : ∀ x, flatDist x 0 ≤ r → φ.val x = ψ.val x) :
    cellMean h φ = cellMean h ψ :=
  congrArg (τ⁻¹ * ·) (integral_congr_ae (ha.mono fun _ h => h φ ψ hφ))


end CriticalNS.Scheme
