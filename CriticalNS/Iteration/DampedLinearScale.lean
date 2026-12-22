module

public import CriticalNS.Iteration.RateDepth
public import CriticalNS.Iteration.DampedLinearStep
public import CriticalNS.Iteration.LayerCommutatorPrice
public import CriticalNS.Scales.BandDepth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 线性交换子的尺度代入

半径下界 C Bᵖ 给出应力指数 1/2+p/4。力保留两种求和上界，
频带深度有界时可取完整的 p。真实延拓半径连同失活区一起满足下界。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier Chart Radial MeasureTheory Set Filter
open scoped Real ENNReal NNReal

variable {E : ℝ → ℝ} {N n k : ℕ} {b a d g p c C R : ℝ}

theorem extended_power (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (had : a ≤ d)
    (E : ℝ → ℝ) (t g : ℝ) :
    c / √d * b^(1-g/2) ≤ extendedRadius E c b a (η b g) t := by
  have hd := ha.trans_le had
  refine le_trans ?_ (extendedRadius_floor hc hb ha (η_pos hb g) E t).2
  calc
    _ ≤ c / √a * b^(1-g/2) := by gcongr
    _ = c*(b/a)*√(a * η b g) := by
      rw [η,Real.sqrt_mul ha.le,Real.sqrt_eq_rpow (b^(-g)),
        ← Real.rpow_mul hb.le,Real.rpow_sub hb,Real.rpow_one,neg_mul,
        show g*(1/2) = g/2 by ring,Real.rpow_neg hb.le]
      have hp := Real.sqrt_pos.mpr ha
      field_simp
      rw [Real.sq_sqrt ha.le]

theorem extended_power_step (hE : LipEnergy E) (hc : 0 < c) (N n : ℕ) (t : ℝ) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d γ₁ N n
    c / √d * b^(1999/2000:ℝ) ≤ extendedRadius E c b a (η b γ₁) t := by
  intro d b a
  rw [← shellRadius_margin.1]
  exact extended_power hc (pace.B_pos N n) (pace.δ_pos (start_pos hE) γ₁ N n)
    (pace.δ_le_start (start_pos hE) γ₁_pos.le N n) E t γ₁

theorem linear_decay (hb : 0 < b) (hc : 0 < C) (hr : C*b^p ≤ R) :
    (√b)⁻¹ * R^(-(1/4:ℝ)) ≤ C^(-(1/4:ℝ)) * b^(-(1/2+p/4)) := by
  have hp := mul_pos hc (Real.rpow_pos_of_pos hb p)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp hr (by norm_num : -(1/4:ℝ) ≤ 0))
      (by positivity : 0 ≤ (√b)⁻¹)).trans_eq ?_
  rw [Real.mul_rpow hc.le (Real.rpow_pos_of_pos hb p).le,← Real.rpow_mul hb.le,
    Real.sqrt_eq_rpow,← Real.rpow_neg hb.le,mul_left_comm,← Real.rpow_add hb,
    show -(1/2:ℝ)+p * -(1/4) = -(1/2+p/4) by ring]

theorem linearStressSeries_power (hb : 0 < b) (hc : 0 < C) (hr : C*b^p ≤ R) :
    linearStressSeries b R ≤ (22/7 * C^(-(1/4:ℝ))) * b^(-(1/2+p/4)) :=
  (mul_le_mul_of_nonneg_left (linear_decay hb hc hr) (by norm_num : (0:ℝ) ≤ 22/7)).trans_eq
    (mul_assoc _ _ _).symm

theorem linearForceSeries_power (hb : 0 < b) (hc : 0 < C) (hr : C*b^p ≤ R) (k : ℕ) :
    let s := 1/2+p/4
    let U := C^(-(1/4:ℝ)) / C
    linearForceSeries b R k ≤ 22/7 * U * b^(-(s+p)) +
      min ((((k:ℝ)+1)/C) * b^(-p)) (4 * √U * b^(-(s+p)/2)) := by
  intro s U
  have hv : 0 < U := by unfold U; positivity
  have hx : ((√b)⁻¹ * R^(-(1/4:ℝ))) / R ≤ U * b^(-(s+p)) := by
    refine (div_le_div₀ (by positivity) (linear_decay hb hc hr) (by positivity) hr).trans_eq ?_
    rw [neg_add s p,Real.rpow_add hb,Real.rpow_neg hb.le p]
    unfold U s
    ring
  unfold linearForceSeries linearStressSeries
  rw [mul_div_assoc, mul_assoc (22/7) U]
  refine add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) (min_le_min ?_ ?_)
  · refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < C*b^p) hr).trans_eq ?_
    rw [Real.rpow_neg hb.le]
    ring
  rw [mul_assoc 4]
  refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hx).trans_eq ?_) (by norm_num)
  rw [Real.sqrt_mul hv.le,Real.sqrt_eq_rpow (b^(-(s+p))),← Real.rpow_mul hb.le,
    show -(s+p)*(1/2) = -(s+p)/2 by ring]

theorem linearForceSeries_count (hb : 1 ≤ b) (hc : 0 < C) (hp : 0 ≤ p) (hr : C*b^p ≤ R)
    (k : ℕ) :
    linearForceSeries b R k ≤ ((22/7*C^(-(1/4:ℝ)) + (k+1))/C) * b^(-p) := by
  have hb₀ := zero_lt_one.trans_le hb
  have he := linearForceSeries_power hb₀ hc hr k
  refine he.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
    (by linarith : -(1/2+p/4+p) ≤ -p)) (by positivity)) (min_le_left _ _)).trans_eq ?_
  ring

theorem linear_series_margins :
    let p : ℝ := 1999/2000
    let s : ℝ := 1/2+p/4
    s = 5999/8000 ∧ (s+p)/2 = 2799/3200 ∧ s - 1/10 = 5199/8000 ∧
      p - 1/10 = 1799/2000 := by norm_num

variable {K V W A : ℝ} {j : ℕ}

def linearBudget (c K A : ℝ) :=
  (cutMotionBase * 20^2 * (c^2*K) +
    3 * (2*(cutSingleCost cost * 20^2) + cutDoubleCost cost * 20^3)) * A

theorem linearBudget_nonneg (c : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A) : 0 ≤ linearBudget c K A := by
  have ha := cutMotionBase_nonneg
  have hb := cutSingleCost_nonneg cost_nonneg
  have hd := cutDoubleCost_nonneg cost_nonneg
  unfold linearBudget
  positivity

theorem linearFactor_polynomial (hN : 2 ≤ N) (hm : 1 ≤ m N n) (c : ℝ)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hA : max W (π*4/3*V) ≤ A * m N n ^ j) :
    linearForceFactor n c K V W ≤ linearBudget c K A * m N n ^ (j+6) ∧
    linearStressFactor n c K V W ≤ linearBudget c K A * m N n ^ (j+6) := by
  have hk := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have h₀ := motionFactor_nonneg n c hK
  have h₁ := cutSingleCost_nonneg hk
  have h₂ := cutDoubleCost_nonneg hk
  have h₃ := cutMotionBase_nonneg
  have h₄ := cutSingleCost_nonneg cost_nonneg
  have h₅ := cutDoubleCost_nonneg cost_nonneg
  have h₆ : m N n ^ 4 ≤ m N n ^ 6 := pow_le_pow_right₀ hm (by decide)
  have hm' := zero_le_one.trans hm
  have hi := (cutMotionCost_scale hN n).trans
    (mul_le_mul_of_nonneg_left h₆ (by positivity))
  have hj := (cutSingleCost_scale hN n).trans
    (mul_le_mul_of_nonneg_left h₆ (by positivity))
  have hq : 0 ≤ max W (π*4/3*V) := le_max_of_le_left hW
  have hle : linearForceFactor n c K V W ≤ linearStressFactor n c K V W := by
    unfold linearForceFactor linearStressFactor
    refine mul_le_mul_of_nonneg_right ?_ hq
    unfold linearForceCost linearStressCost
    exact max_le (by linarith) (by linarith)
  suffices hs : linearStressFactor n c K V W ≤ linearBudget c K A * m N n ^ (j+6) from
    ⟨hle.trans hs,hs⟩
  refine (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ c^2*K))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2))
      (cutDoubleCost_scale hN n)) (by norm_num : (0:ℝ) ≤ 3))) hA hq (by positivity)).trans_eq ?_
  rw [linearBudget,pow_add]
  ring

def linearStressBudget (c K A C : ℝ) :=
  linearBudget c K A * (22/7 * C^(-(1/4:ℝ)))

def linearForceBudget (c K A C d : ℝ) :=
  linearBudget c K A * ((22/7 * C^(-(1/4:ℝ)) + depthCost d γ₁ γ₂) / C)

theorem linear_polynomial (hN : 2 ≤ N) (hm : 1 ≤ m N n)
    (hd : 0 < d) (hc : 0 < C) (hR : C * pace.B N n^(1999/2000:ℝ) ≤ R)
    (hℓ : η (pace.B N n) γ₂ ≤ (1/pace.L d γ₁ N n)/2^k)
    (c : ℝ) (hK : 0 ≤ K) (hW : 0 ≤ W) (hA₀ : 0 ≤ A)
    (hA : max W (π*4/3*V) ≤ A * m N n ^ j) :
    linearForceFactor n c K V W * linearForceSeries (pace.B N n) R k ≤
      linearForceBudget c K A C d * m N n ^ (j+10) * pace.B N n^(-(1999/2000:ℝ)) ∧
    linearStressFactor n c K V W * linearStressSeries (pace.B N n) R ≤
      linearStressBudget c K A C * m N n ^ (j+6) * pace.B N n^(-(5999/8000:ℝ)) := by
  have hb := pace.B_pos N n
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hm₀ := m_nonneg N n
  have hL := linearBudget_nonneg c hK hA₀
  obtain ⟨hF,hS⟩ := linearFactor_polynomial hN hm c hK hW hA
  constructor
  · have h₁ := linearForceSeries_count (pace.B_ge_one N n) hc (by norm_num) hR k
    have h₂ := pace.depth_le hd γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le hm hℓ
    have h₃ : 22/7*C^(-(1/4:ℝ)) ≤ 22/7*C^(-(1/4:ℝ)) * m N n ^ 4 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)
    have h₄ := h₁.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add h₃ h₂) hc.le) (by positivity))
    refine (mul_le_mul hF h₄ (linearForceSeries_nonneg hb hR₀ k) (by positivity)).trans_eq ?_
    rw [linearForceBudget,pow_add,pow_add]
    ring
  have h₁ := linearStressSeries_power hb hc hR
  refine (mul_le_mul hS h₁ (linearStressSeries_nonneg hb hR₀) (by positivity)).trans_eq ?_
  rw [linearStressBudget,show (1/2+(1999/2000:ℝ)/4)=5999/8000 by norm_num]
  ring

theorem eventually_polynomial_decay {θ ε C p : ℝ} (hθ : θ < p)
    (hC : 0 ≤ C) (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ j * pace.B N n^(-p) < ε * pace.B N n^(-θ) := by
  filter_upwards [pace.polynomial_rpow_lt (sub_pos.mpr hθ) hC (j : ℝ) hε] with N h
  intro n
  have hb := pace.B_pos N n
  have hh := h n
  rw [Real.rpow_natCast] at hh
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hb (-θ)))
  rw [mul_assoc _ (pace.B N n ^ (-(p-θ))),← Real.rpow_add hb,show -(p-θ) + -θ = -p by ring]

theorem eventual_linear {θ η₀ ε : ℝ} (hE : LipEnergy E) (hc : 0 < c)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (j : ℕ)
    (hθ : θ < 1999/2000) (hη : η₀ < 5999/8000) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ V W t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let R := extendedRadius E c b a (η b γ₁) t
      η b γ₂ ≤ (1/pace.L d γ₁ N n)/2^k → 0 ≤ W → max W (π*4/3*V) ≤ A*m N n^j →
      linearForceFactor n c K V W * linearForceSeries b R k < ε * b^(-θ) ∧
      linearStressFactor n c K V W * linearStressSeries b R < ε * b^(-η₀) := by
  let d := 1+supEnergy E
  let C := c / √d
  have hd : 0 < d := start_pos hE
  have hC : 0 < C := by unfold C; positivity
  have hL := linearBudget_nonneg c hK hA
  have hdepth := depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le
  have hF : 0 ≤ linearForceBudget c K A C d := by unfold linearForceBudget; positivity
  have hS : 0 ≤ linearStressBudget c K A C := by unfold linearStressBudget; positivity
  filter_upwards [eventually_polynomial_decay (pace := pace) hθ hF hε (j+10),
    eventually_polynomial_decay (pace := pace) hη hS hε (j+6),eventually_ge_atTop (2:ℕ),
    eventually_m (eventually_ge_atTop (1:ℝ))] with N h₁ h₂ hN hm
  intro n k V W t _ _ _ _ hℓ hW hh
  obtain ⟨hf,hs⟩ := linear_polynomial (pace := pace) hN (hm n) hd hC
    (extended_power_step (pace := pace) hE hc N n t) hℓ c hK hW hA hh
  exact ⟨hf.trans_lt (h₁ n),hs.trans_lt (h₂ n)⟩

open CriticalNS.Scheme

theorem eventual_linear_grid {T U₀ M₀ κ θ η₀ ε : ℝ} (hE : LipEnergy E) (hc : 0 < c)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (i j : ℕ)
    (hθ : θ < 1999/2000) (hη : η₀ < 5999/8000) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M t : ℝ, ∀ H : Option ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let ℓ := (1/pace.L d γ₁ N n)/2^k
      let R := extendedRadius E c b a (η b γ₁) t
      let S := gridSelection pace T d γ₁ N n ℓ
      let P₀ := potentialTop S (2*orbitBudget U) p hκ H (M+rawBudget U)
      let Q₀ := potentialOne b γ₂ (2*orbitBudget U) hκ (M+rawBudget U)
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      linearForceFactor n c K P₀ Q₀ * linearForceSeries b R k < ε * b^(-θ) ∧
      linearStressFactor n c K P₀ Q₀ * linearStressSeries b R < ε * b^(-η₀) := by
  let d := 1+supEnergy E
  let W := timeInputCost U₀ M₀
  let A := max (oneScale W hκ) (π*4/3*topScale T d γ₁ W p hκ)
  have hw : 0 ≤ W := timeInputCost_nonneg hu hm
  have ho : 0 ≤ oneScale W hκ := mul_nonneg (oneFactor_nonneg hκ) hw
  have hA : 0 ≤ A := le_max_of_le_left ho
  filter_upwards [eventual_linear (pace := pace) hE hc hK hA (max i j + 44) hθ hη hε,
    eventual_time_coefficients (pace := pace) hT (start_pos hE) γ₁_pos.le hw hp hκ₀ hκ (max i j),
    eventually_m (eventually_ge_atTop (1:ℝ))] with N h hprice hN
  intro n k U M t H _ b _ ℓ _ _ P₀ Q₀ hℓ hU hM h₁ h₂
  have hA₀ := mul_nonneg zero_le_two (orbitBudget_nonneg hU)
  have hB₀ := add_nonneg hM (rawBudget_nonneg hU)
  have hh := hprice n ℓ _ _ H hℓ hA₀ hB₀ (timeInput_polynomial (hN n) hU hu hm h₁ h₂)
  have hQ₀ : 0 ≤ Q₀ := potentialOne_nonneg (pace.B_pos N n) _ hA₀ hκ₀ hκ hB₀
  refine h n k P₀ Q₀ t hℓ hQ₀ (max_le ?_ ?_)
  · exact hh.2.1.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ (hN n)
      (Nat.le_add_right _ _)) (pow_nonneg (m_nonneg N n) _) hA)
  exact (mul_le_mul_of_nonneg_left hh.1 (by positivity : (0:ℝ) ≤ π*4/3)).trans
    ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (m_nonneg N n) _)))

end CriticalNS.Scale
