module

public import Hexagon.CellAverage
public import Mathlib.Topology.Semicontinuity.Basic

/-! 第 2.1 节两个分布范数的共同时间平均。保留原来逐时两项之和，不拆分上界。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Fourier

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


section Dual
variable {V X Y : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {J : V →ₗ[ℝ] X} {K : V →ₗ[ℝ] Y}

theorem dualSize_pair_iff {G : V →ₗ[ℝ] ℝ} {U : ℝ} (hU : 0 ≤ U) :
    dualSize J G + dualSize K G ≤ ENNReal.ofReal U ↔
      ∀ φ, ‖J φ‖ ≤ 1 → ∀ ψ, ‖K ψ‖ ≤ 1 → |G φ| + |G ψ| ≤ U := by
  constructor
  · intro h φ hφ ψ hψ
    rw [← ENNReal.ofReal_le_ofReal_iff hU, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine (add_le_add ?_ ?_).trans h
    · exact le_iSup_of_le φ (le_iSup_of_le hφ le_rfl)
    · exact le_iSup_of_le ψ (le_iSup_of_le hψ le_rfl)
  · intro h
    refine ENNReal.biSup_add_biSup_le' ⟨0, by simp⟩ ⟨0, by simp⟩ fun φ hφ ψ hψ => ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h φ hφ ψ hψ)

theorem dualSize_lowerSemicontinuous {T : Type*} [TopologicalSpace T]
    {F : T → V →ₗ[ℝ] ℝ} (h : ∀ v, Continuous fun t => F t v) (J : V →ₗ[ℝ] X) :
    LowerSemicontinuous fun t => dualSize J (F t) := by
  unfold dualSize
  exact lowerSemicontinuous_biSup fun v _ =>
    (ENNReal.continuous_ofReal.comp (h v).abs).lowerSemicontinuous

end Dual
end Hexagon.Fourier
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Damped
open scoped Real ENNReal Topology

variable {τ s D : ℝ} {F : ℝ → Residual}

theorem cellMean_dual_pair_integral {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {J : SpatialTest →ₗ[ℝ] X} {K : SpatialTest →ₗ[ℝ] Y}
    {U : ℝ → ℝ} (ht : 0 < τ) (h : CellIntegrable τ s F) (hU : IntegrableOn U (cell τ s))
    (hpos : ∀ᵐ t ∂volume.restrict (cell τ s), 0 ≤ U t)
    (hb : ∀ᵐ t ∂volume.restrict (cell τ s),
      dualSize J (F t) + dualSize K (F t) ≤ ENNReal.ofReal (U t)) :
    dualSize J (cellMean h) + dualSize K (cellMean h) ≤
      ENNReal.ofReal (τ⁻¹ * ∫ t in cell τ s, U t) := by
  refine (dualSize_pair_iff
    (mul_nonneg (inv_pos.mpr ht).le (integral_nonneg_of_ae hpos))).mpr fun φ hφ ψ hψ => ?_
  rw [cellMean_apply, cellMean_apply, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr ht).le
  refine (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs).trans ?_
  rw [← integral_add (h φ).abs (h ψ).abs]
  refine integral_mono_ae ((h φ).abs.add (h ψ).abs) hU ?_
  filter_upwards [hb, hpos] with t hbt hpt
  exact (dualSize_pair_iff hpt).mp hbt φ hφ ψ hψ

theorem cellMean_force_stress {U : ℝ} (ht : 0 < τ) (h : CellIntegrable τ s F) (hU : 0 ≤ U)
    (hb : ∀ᵐ t ∂volume.restrict (cell τ s),
      forceNorm (F t) + stressNorm D (F t) ≤ ENNReal.ofReal U) :
    forceNorm (cellMean h) + stressNorm D (cellMean h) ≤ ENNReal.ofReal U := by
  refine (cellMean_dual_pair_integral (J := forceTest) (K := stressTest D) (U := fun _ => U)
    ht h (integrableOn_const (by simp [cell])) (ae_of_all _ fun _ => hU) hb).trans_eq ?_
  rw [setIntegral_const, cell_volume ht.le, smul_eq_mul, inv_mul_cancel_left₀ ht.ne']

end Hexagon.Positive
