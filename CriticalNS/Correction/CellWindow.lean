module

public import CriticalNS.Correction.CellGrid
public import CriticalNS.Correction.EventualCellMisfit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 逐格检查源的支撑。时间平均取半开格，活动性和轨道窗口均用闭区间。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse Radial
open scoped ENNReal NNReal
variable {B a c g t D : ℝ} {E : ℝ → ℝ} {K : ℝ≥0} {n : ℕ} {j : ℤ}
  {F : ℝ → Residual}

def wide (B : ℝ) (j : ℤ) :=
  Icc (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j))

theorem midpoint_mem_wide (hb : 0 < B) (j : ℤ) : midpoint B j ∈ wide B j := by
  have ht := τ_pos hb
  unfold wide lowerEdge upperEdge
  exact ⟨by linarith,by linarith⟩

theorem cell_subset_wide (hb : 0 < B) (j : ℤ) :
    cell (τ B) (midpoint B j) ⊆ wide B j :=
  (cell_sub_enlarged (τ_pos hb).le _).trans Ioc_subset_Icc_self

theorem wide_diam (j : ℤ) (s) (hs : s ∈ wide B j) (t) (ht : t ∈ wide B j) :
    |s-t| ≤ 4 * τ B / 3 := by
  unfold wide lowerEdge upperEdge at hs ht
  rw [abs_le]
  constructor <;> linarith [hs.1,ht.1,hs.2,ht.2]

theorem wide_active (hb : 0 < B) (ha : 0 < a) (h : activeCell (energyAt E B a) j) :
    ∃ t ∈ wide B j, 2 < energyTime E B a t := by
  obtain ⟨s,hs,hs'⟩ := h
  have ht := τ_pos hb
  refine ⟨τ B * s,?_,by rwa [energyTime_eq E hb ha,mul_div_cancel_left₀ _ ht.ne']⟩
  unfold wide lowerEdge upperEdge midpoint
  obtain ⟨hl,hr⟩ := abs_le.mp hs
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl ht.le,mul_le_mul_of_nonneg_left hr ht.le]

theorem wide_bounds (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < B) (ha : 0 < a)
    (hη : 6 * η B g ≤ 2) (hw : windowRate K B a g < zeta n/20)
    (h : activeCell (energyAt E B a) j) :
    (∀ s ∈ wide B j, 2 * η B g < energyTime E B a s) ∧
    ∀ s ∈ wide B j, ∀ t ∈ wide B j,
      |shellRadius E c B a s - shellRadius E c B a t| / shellRadius E c B a t < zeta n/10 := by
  obtain ⟨u,hu,hu'⟩ := wide_active hb ha h
  exact active_window he hK hc hb ha hw (fun s hs t ht =>
    (wide_diam (B := B) j s hs t ht).trans (by linarith [τ_pos hb])) ⟨u,hu,hη.trans hu'.le⟩

theorem layer_moving {R S i : ℝ} (hS : 0 < S) (hi : 0 ≤ i) (hi' : i ≤ 20)
    (hr : |R-S| / S < zeta n/10) :
    layer n R i < layer n S (i+3/40) := by
  have h := layer_range n zero_lt_one hi hi'
  rw [layer,mul_one] at h
  have hz := zeta_pos n
  have hu := (le_abs_self _).trans_lt ((div_lt_iff₀ hS).mp hr)
  have ht := mul_lt_mul_of_pos_left hu (show 0 < beta n + i*zeta n by linarith [h.1])
  have ht' := mul_lt_mul_of_pos_right h.2 (show 0 < zeta n/10*S by positivity)
  unfold layer
  linarith

theorem inactive_mean (hb : 0 < B) (ha : 0 < a)
    (hi : CellIntegrable (τ B) (midpoint B j) F)
    (hz : ∀ᵐ s, energyTime E B a s ≤ 2 → F s = 0)
    (h : ¬activeCell (energyAt E B a) j) : cellMean hi = 0 := by
  apply cellMean_zero
  filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem measurableSet_Ioc] with s hs hm
  apply hs
  rw [energyTime_eq E hb ha]
  exact le_of_not_gt fun he => h ⟨s/τ B,cell_distance hb hm,he⟩


/-- 以全部无散测试的球上相等为准，不给投影后的分布强加点态支撑。 -/
def LocalResidualAt (r : ℝ) (G : Residual) : Prop :=
  ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ r → φ.val x = ψ.val x) → G φ = G ψ

theorem LocalResidualAt.mono {r s : ℝ} {G : Residual} (h : LocalResidualAt r G) (hrs : r ≤ s) :
    LocalResidualAt s G :=
  fun φ ψ he => h φ ψ fun x hx => he x (hx.trans hrs)

theorem mean_support (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < B) (ha : 0 < a) (hD : 0 < D)
    (hη : 6 * η B g ≤ 2) (hw : windowRate K B a g < zeta n/20)
    (hi : CellIntegrable (τ B) (midpoint B j) F)
    (hs : ∀ᵐ s, LocalResidualAt (beta n * shellRadius E c B a s / D) (F s))
    (h : activeCell (energyAt E B a) j) :
    let R := shellRadius E c B a (midpoint B j)
    2 * η B g < energyTime E B a (midpoint B j) ∧
      LocalResidualAt (layer n R 2 / D) (cellMean hi) := by
  obtain ⟨hl,hr⟩ := wide_bounds he hK hc hb ha hη hw h
  have hm := midpoint_mem_wide hb j
  have hp := shellRadius_pos he hc hb ha (hl _ hm).le
  refine ⟨hl _ hm,cellMean_agree hi ?_⟩
  filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem measurableSet_Ioc] with s hs' hmem
  apply hs'.mono
  apply div_le_div_of_nonneg_right _ hD.le
  rw [← layer_zero]
  exact (layer_moving hp le_rfl (by norm_num : (0:ℝ) ≤ 20)
    (hr s (cell_subset_wide hb j hmem) _ hm)).le.trans
      ((layer_strict n hp).monotone (by norm_num))


end CriticalNS.Scheme
