module

public import CriticalNS.Vortex.DampedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 自由分界给出的阻尼配对增益

两端界以 2/3 与 1/3 次幂相乘。分界参数从尺度公式中消失，
保留长波因子和每个额外空间导数的代价。这里改进的仅是阻尼配对项。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory

variable {B d L r₀ t P Q s γ z : ℝ} {v : Velocity}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Torus → E}

def balancedCost (B d β s : ℝ) : ℝ :=
  B ^ ((2 - 2 * β) / 3) * d ^ (-(1/3 : ℝ)) * s ^ (1/3 : ℝ)

def balancedConstant (z P Q : ℝ) : ℝ :=
  (midConstant * z + farConstant * (z ^ 2)⁻¹) * (P ^ (2/3 : ℝ) * Q ^ (1/3 : ℝ))

theorem balancedConstant_nonneg (hz : 0 ≤ z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 ≤ balancedConstant z P Q := by
  unfold balancedConstant
  have hmid := midConstant_nonneg
  have hfar := farConstant_nonneg
  positivity

theorem balanced_scale (hB : 0 < B) (hd : 0 < d)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hs : 0 ≤ s) (β : ℝ) :
    Real.sqrt B * ((P * B ^ (-β) * (d ^ 2)⁻¹) ^ (2/3 : ℝ) *
      (Q * Real.sqrt B * d ^ 3 * s) ^ (1/3 : ℝ)) =
    (P ^ (2/3 : ℝ) * Q ^ (1/3 : ℝ)) * balancedCost B d β s := by
  have hd₂ : (d ^ 2)⁻¹ = d ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hd.le]; norm_num
  have hd₃ : d ^ 3 = d ^ (3 : ℝ) := by norm_num
  have h₁ : B ^ ((2 - 2*β) / 3) =
      (B ^ (1/2 : ℝ) * B ^ (-β * (2/3))) * B ^ ((1/2 : ℝ) * (1/3)) := by
    rw [← Real.rpow_add hB, ← Real.rpow_add hB]
    congr 1
    ring
  have h₂ : d ^ (-(1/3 : ℝ)) = d ^ (-(2 : ℝ) * (2/3)) * d ^ ((3 : ℝ) * (1/3)) := by
    rw [← Real.rpow_add hd]
    norm_num
  rw [hd₂, hd₃, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hP (by positivity), Real.mul_rpow (by positivity) hs,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hQ (by positivity),
    ← Real.rpow_mul hB.le, ← Real.rpow_mul hd.le, ← Real.rpow_mul hB.le,
    ← Real.rpow_mul hd.le, balancedCost, h₁, h₂]
  ring

theorem pairing_balanced {β : ℝ} (hL : 0 < L) (h₀ : 0 < r₀)
    (hB : 0 < B) (hd : 0 < d) (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hs : 0 ≤ s)
    (hv : SmoothSlice (v t)) (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ P * B ^ (-β) * (d ^ 2)⁻¹)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * Real.sqrt B * d ^ 3 * s) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      balancedConstant z P Q * balancedCost B d β s := by
  refine (pairing_interpolation hz hL h₀ hv hΔ hY hU hA).trans_eq ?_
  rw [mul_assoc, balanced_scale hB hd hP hQ hs, balancedConstant]
  ring


/-- 对每个固定分界，平衡后的代价正是原两项尺度的加权几何平均。 -/
theorem balanced_eq_geometric (hB : 0 < B) (hd : 0 < d) (hs : 0 ≤ s) (α β : ℝ) :
    balancedCost B d β s =
      (B ^ (1/2 + α - β) * d⁻¹) ^ (2/3 : ℝ) *
      (B ^ (1 - 2 * α) * (d * s)) ^ (1/3 : ℝ) := by
  have h₁ : B ^ ((2 - 2*β) / 3) =
      B ^ ((1/2 + α - β) * (2/3)) * B ^ ((1 - 2*α) * (1/3)) := by
    rw [← Real.rpow_add hB]
    congr 1
    ring
  have h₂ : d ^ (-(1/3 : ℝ)) = (d⁻¹) ^ (2/3 : ℝ) * d ^ (1/3 : ℝ) := by
    rw [Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, ← Real.rpow_add hd]
    norm_num
  rw [balancedCost, h₁, h₂, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hd.le hs,
    ← Real.rpow_mul hB.le, ← Real.rpow_mul hB.le]
  ring

theorem geometric_le_max {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (2/3 : ℝ) * y ^ (1/3 : ℝ) ≤ max x y := by
  have hm : 0 ≤ max x y := hx.trans (le_max_left _ _)
  rcases hm.eq_or_lt with hzero | hpos
  · have h₀ : x = 0 := le_antisymm ((le_max_left _ _).trans hzero.ge) hx
    rw [h₀, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0), zero_mul]
    exact le_max_left _ _
  calc
    _ ≤ (max x y) ^ (2/3 : ℝ) * (max x y) ^ (1/3 : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow hx (le_max_left _ _) (by norm_num))
        (Real.rpow_le_rpow hy (le_max_right _ _) (by norm_num)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hpos]; norm_num

theorem balanced_le_bCost (hB : 0 < B) (hd : 0 < d) :
    balancedCost B d (3/2) (sigma d) ≤ bCost B d := by
  have hs := (sigma_pos hd).le
  rw [balanced_eq_geometric hB hd hs (11/20),
    show (1/2 + 11/20 - 3/2 : ℝ) = -(9/20) by norm_num,
    show (1 - 2 * (11/20) : ℝ) = -(1/10) by norm_num, bCost]
  exact (geometric_le_max (by positivity) (by positivity)).trans
    (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))

/-- 以 d ≥ B^(−γ) 还原任意阶空间导数损失。 -/
theorem balanced_uniform (hB : 0 < B) (hd : B ^ (-γ) ≤ d) (β : ℝ) (j : ℕ) :
    (d⁻¹) ^ j * balancedCost B d β (sigma d) ≤
      B ^ ((2 - 2 * β) / 3 + ((j : ℝ) + 1/3) * γ) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have h₁ : (d⁻¹) ^ j * d ^ (-(1/3 : ℝ)) = d ^ (-((j : ℝ) + 1/3)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd'.le, ← Real.rpow_add hd']
    congr 1
    ring
  have h₂ : d ^ (-((j : ℝ) + 1/3)) ≤ B ^ (((j : ℝ) + 1/3) * γ) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hB _) hd
      (by exact neg_nonpos.mpr (by positivity))).trans_eq ?_
    rw [← Real.rpow_mul hB.le]
    congr 1
    ring
  calc
    _ = B ^ ((2 - 2 * β) / 3) *
        (((d⁻¹) ^ j * d ^ (-(1/3 : ℝ))) * sigma d ^ (1/3 : ℝ)) := by
      unfold balancedCost
      ring
    _ ≤ B ^ ((2 - 2 * β) / 3) * B ^ (((j : ℝ) + 1/3) * γ) := by
      rw [h₁]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one (sigma_pos hd').le (sigma_le_one d) (by norm_num))).trans h₂)
        (by positivity)
    _ = _ := (Real.rpow_add hB _ _).symm

theorem balanced_constraint (β γ η : ℝ) (j : ℕ) :
    ((2 - 2*β)/3 + ((j : ℝ) + 1/3) * γ ≤ -η) ↔
      2 + (3*(j : ℝ) + 1) * γ + 3*η ≤ 2*β := by
  constructor <;> intro h <;> linarith

theorem balanced_public (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) :
    balancedCost B d (3 / 2) (sigma d) ≤ B ^ (-Scale.commutatorDecay) ∧
    d⁻¹ * balancedCost B d (3 / 2) (sigma d) ≤ B ^ (-Scale.commutatorForceDecay) := by
  have h₀ := balanced_uniform hB hd (3 / 2) 0
  have h₁ := balanced_uniform hB hd (3 / 2) 1
  rw [pow_zero, one_mul, show (2 - 2 * (3 / 2 : ℝ)) / 3 + ((↑(0 : ℕ) : ℝ) + 1 / 3) * Scale.γ₂ =
      -Scale.commutatorDecay by unfold Scale.commutatorDecay; push_cast; ring] at h₀
  rw [pow_one, show (2 - 2 * (3 / 2 : ℝ)) / 3 + ((↑(1 : ℕ) : ℝ) + 1 / 3) * Scale.γ₂ =
      -Scale.commutatorForceDecay by unfold Scale.commutatorForceDecay; push_cast; ring] at h₁
  exact ⟨h₀, h₁⟩

/-- 公开参数下的一项配对，所有系数与幂次均显式给出。 -/
theorem pairing_public (hL : 0 < L) (h₀ : 0 < r₀)
    (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hv : SmoothSlice (v t)) (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ P * Scale.τ B * (d ^ 2)⁻¹)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * Real.sqrt B * d ^ 3 * sigma d) :
    let T := L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx)
    T ≤ balancedConstant z P Q * B ^ (-Scale.commutatorDecay) ∧
    d⁻¹ * T ≤ balancedConstant z P Q * B ^ (-Scale.commutatorForceDecay) := by
  rw [Scale.τ_rpow hB] at hU
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have h := pairing_balanced (β := 3/2) hL h₀ hB hd' hz hP hQ (sigma_pos hd').le hv hΔ hY hU hA
  have hc := balancedConstant_nonneg hz.le hP hQ
  obtain ⟨h₁, h₂⟩ := balanced_public hB hd
  refine ⟨h.trans (mul_le_mul_of_nonneg_left h₁ hc), ?_⟩
  have h' := mul_le_mul_of_nonneg_left h (inv_pos.mpr hd').le
  rw [mul_left_comm d⁻¹ (balancedConstant z P Q)] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left h₂ hc)

end CriticalNS.Damped
