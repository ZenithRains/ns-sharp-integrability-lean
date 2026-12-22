module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.GridWaveEnergy
public import CriticalNS.Iteration.DampedPublic
public import CriticalNS.Correction.PlacementScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 分别使用两项有符号配对。时间修正的能量预算只用到两项速度，最差幂次是 9/100。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill
open scoped Real RealInnerProductSpace Topology

variable {v y w : Slice} {l b ρ P Q K L ℓ M C F g : ℝ} {S : TensorField}

theorem energy_two_increments (hv : SmoothSlice v) (hy : SmoothSlice y) (hw : SmoothSlice w)
    (l M : ℝ) :
    |(∫ x, ‖(v+y+w) x‖^2 ∂boxVolume l) - (∫ x, ‖v x‖^2 ∂boxVolume l) - M| ≤
      2*|energyPair l v y| + (∫ x, ‖y x‖^2 ∂boxVolume l) +
      (2*|energyPair l (v+y) w| + |(∫ x, ‖w x‖^2 ∂boxVolume l) - M|) := by
  have h₁ := energy_increment_bound (M := 0) hv hy l
  rw [sub_zero,sub_zero,abs_of_nonneg (show 0 ≤ (∫ x, ‖y x‖^2 ∂boxVolume l) from
    integral_nonneg fun _ => sq_nonneg _)] at h₁
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
    (add_le_add h₁ (energy_increment_bound (M := M) (hv.add hy) hw l)))
  congr 1
  ring

def correctionEnergyPrice (L ℓ b ρ P Q : ℝ) :=
  2*totalPairPrice L ℓ b ρ P Q + squareMass b ℓ P Q

theorem correctionEnergyPrice_bound (hy : TotalBounds l⁻¹ ℓ b ρ P Q K v y S) :
    2*|energyPair l v y| + physicalEnergy l⁻¹ y ≤ correctionEnergyPrice l⁻¹ ℓ b ρ P Q := by
  have hp := hy.pair
  rw [inv_inv] at hp
  exact add_le_add (mul_le_mul_of_nonneg_left hp zero_le_two) hy.energy

theorem energy_two_prices (hv : SmoothSlice v) (hy : SmoothSlice y)
    (hc : 2*|energyPair l v y| + physicalEnergy l⁻¹ y ≤ C)
    (hw : SmoothSlice w) (h : |energyPair l (v+y) w| + |(∫ x, ‖w x‖^2 ∂boxVolume l) - M| ≤ F) :
    |physicalEnergy l⁻¹ (v+y+w) - physicalEnergy l⁻¹ v - M| ≤ C + 2*F := by
  rw [physicalEnergy,inv_inv] at hc
  rw [physicalEnergy,physicalEnergy,inv_inv]
  refine (energy_two_increments hv hy hw l M).trans (add_le_add hc ?_)
  linarith [abs_nonneg ((∫ x, ‖w x‖^2 ∂boxVolume l) - M)]

theorem pairPrice_public (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) :
    2 * bandPairPrice b ρ P Q ≤ publicBandConstant ρ P Q K * b ^ (-stressDecay) := by
  have hc := curlPrice_nonneg hρ hP hQ
  have hv := fineValue_nonneg
  have hs := fineSlope_nonneg
  have hn : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg _
  have h2 : √2 ≤ 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have he : 2 * (√2 * curlPrice ρ P Q + fineValue * P) ≤ publicBandConstant ρ P Q K := by
    unfold publicBandConstant
    linarith [mul_nonneg (by positivity : 0 ≤ 1 + √2) hK, mul_nonneg hs hP, mul_nonneg hv hP,
      mul_le_mul_of_nonneg_right h2 hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _).le)
  rw [bandPairPrice, fineMassPrice, mul_assoc 2 (_ + _), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
      (neg_le_neg stressDecay_lt_commutatorDecay.le))
      (mul_nonneg hn hc)) le_rfl) zero_le_two

theorem correctionEnergyPrice_public (hb : 1 ≤ b) (hℓ : b ^ (-γ₂) ≤ ℓ) (hρ : 0 ≤ ρ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (L : ℝ) :
    correctionEnergyPrice L ℓ b ρ P Q ≤ publicErrorConstant L ℓ ρ P Q K * b ^ (-stressDecay) := by
  have hb' := zero_lt_one.trans_le hb
  have h₀ := sqrtBandFactor_pos 0
  have h₁ := sqrtBandFactor_pos 1
  have hs : P * Q * (sqrtBandFactor 0) ^ 2 ≤
      P * Q * (sqrtBandFactor 0 * sqrtBandFactor 1 + 2 * (sqrtBandFactor 0) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hP hQ)
    linarith [sq_nonneg (sqrtBandFactor 0), mul_pos h₀ h₁]
  rw [correctionEnergyPrice, totalPairPrice, mul_left_comm, publicErrorConstant, add_mul, add_comm]
  exact add_le_add
    ((squareMass_margin hb' hℓ hP hQ).trans
      (mul_le_mul hs (Real.rpow_le_rpow_of_exponent_le hb
        (neg_le_neg stressDecay_lt_squareMassDecay.le)) (by positivity)
        (by positivity)))
    ((mul_le_mul_of_nonneg_left (pairPrice_public hb hρ hP hQ hK)
      (Nat.cast_nonneg (Fintype.card (Bands L ℓ)))).trans_eq (mul_assoc _ _ _).symm)

theorem correctionEnergyPrice_margin {p : ℝ} (hb : 1 ≤ b) (hℓ : b ^ (-γ₂) ≤ ℓ) (hρ : 0 ≤ ρ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hc : publicErrorConstant L ℓ ρ P Q K ≤ C * b ^ p) :
    correctionEnergyPrice L ℓ b ρ P Q ≤ C * b ^ (p - stressDecay) := by
  have hb' := zero_lt_one.trans_le hb
  refine (correctionEnergyPrice_public hb hℓ hρ hP hQ hK L).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  rw [mul_assoc, ← Real.rpow_add hb', sub_eq_add_neg]

theorem correctionEnergyPrice_applied (hb : 1 ≤ b) (hℓ : b ^ (-γ₂) ≤ ℓ) (hρ : 0 ≤ ρ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hc : publicErrorConstant l⁻¹ ℓ ρ P Q K ≤ C * b ^ γ₂)
    (hy : TotalBounds l⁻¹ ℓ b ρ P Q K v y S) :
    2 * |energyPair l v y| + physicalEnergy l⁻¹ y ≤ C * b ^ (-forceDecay) := by
  have h := correctionEnergyPrice_margin hb hℓ hρ hP hQ hK hc
  rw [show γ₂ - stressDecay = -forceDecay by unfold stressDecay forceDecay; ring] at h
  exact (correctionEnergyPrice_bound hy).trans h

theorem eventual_grid_energy_budget {p q : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hp : g < p) (hq : g < q) (k k' : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * pace.B N n ^ (-p) +
      2 * (F * m N n ^ k' * pace.B N n ^ (-q)) ≤ η (pace.B N n) g / 10 := by
  filter_upwards [pace.polynomial_rpow_lt (sub_pos.mpr hp) hC k (by norm_num : (0 : ℝ) < 1 / 20),
    pace.polynomial_rpow_lt (sub_pos.mpr hq) hF k' (by norm_num : (0 : ℝ) < 1 / 40)] with N hN hN'
  intro n
  have h := mul_lt_mul_of_pos_right (hN n) (η_pos (pace.B_pos N n) g)
  have h' := mul_lt_mul_of_pos_right (hN' n) (η_pos (pace.B_pos N n) g)
  rw [mul_assoc, η, ← Real.rpow_add (pace.B_pos N n), show -(p - g) + -g = -p by ring] at h
  rw [mul_assoc, η, ← Real.rpow_add (pace.B_pos N n), show -(q - g) + -g = -q by ring] at h'
  unfold η
  linarith

theorem eventual_grid_energy_public (hC : 0 ≤ C) (hF : 0 ≤ F) (k k' : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * pace.B N n ^ (-forceDecay) +
      2 * (F * m N n ^ k' * pace.B N n ^ (-(11 / 20 : ℝ))) ≤ η (pace.B N n) γ₁ / 10 :=
  eventual_grid_energy_budget (pace := pace) hC hF γ₁_lt_forceDecay
    (by linarith [γ₁_lt_one_fifteenth]) k k'

theorem restored_energy_slice (hb : 0 < b) (hl : 0 < l) (u : Slice) :
    (∫ x, ‖(Scale.U b l • u) x‖^2 ∂dx) / (b*l) = physicalEnergy l⁻¹ u := by
  rw [physicalEnergy,inv_inv,integral_boxVolume hl]
  simp only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (U_pos hb hl).le,mul_pow,integral_const_mul]
  rw [← U_energy hb hl]
  have hu := U_pos hb hl
  field_simp

theorem energy_gap_physical {r o a : ℝ} (hb : 0 < b) (hl : 0 < l)
    (ha : 0 < a) (hs : a ≤ 1/16)
    (hg : gap r (b*l) o) (ho : o / (b*l) = physicalEnergy l⁻¹ v)
    (hz : r ≤ 2*(b*l*a) → v+y+w = 0)
    (hv : SmoothSlice v) (hy : SmoothSlice y) (hw : SmoothSlice w)
    (hc : 2*|energyPair l v y| + physicalEnergy l⁻¹ y ≤ C)
    (hf : |energyPair l (v+y) w| +
      |(∫ x, ‖w x‖^2 ∂boxVolume l) - Energy.target a (r/(b*l)) ((r-o)/(b*l))^2| ≤ F)
    (he : C + 2*F ≤ a/10) :
    gap r (b*l*a) (∫ x, ‖(Scale.U b l • (v+y+w)) x‖^2 ∂dx) := by
  refine gap_next (mul_pos hb hl) ha hs hg ?_ ?_
  · intro h
    simp [hz h]
  · intro _
    rw [sub_div,restored_energy_slice hb hl,ho]
    exact (energy_two_prices hv hy hc hw hf).trans he

end CriticalNS.Scheme
