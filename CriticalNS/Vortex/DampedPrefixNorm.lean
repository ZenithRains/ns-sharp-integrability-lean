module

public import CriticalNS.Vortex.DampedHeatNorm
public import CriticalNS.Vortex.DampedTimeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 两时间前缀的物理积分估计

热终值 t 无需属于输运窗口。间隔与热衰减率均保留为独立参数。
时间权重若在热龄小于 D 的区间消失，指数还保留截尾增益。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

/-- 物理旧速度在输运窗口上的三个输入，与频带及热终值无关。 -/
structure TransportOn (v : Velocity) (a b : ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)
  smooth : ∀ r ∈ Icc a b, SmoothSlice (v r)
  div : ∀ r ∈ Icc a b, divergenceX (v r) = 0

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ}
  {Y : ι → ℝ → Slice} {L d r₀ a b σ t A W τ rate D : ℝ} {k : ℕ} {v : Velocity}

/-- 部分前缀允许为空，逐原子估计只需要在当前前缀验证。 -/
theorem TransportOn.prefix_one (hv : TransportOn v a b) (hL : 0 < L)
    (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6) (hσ : σ ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ≤ σ → s j ∈ Icc a b)
    (hτ : 0 < τ) (hsp : Spaced I s τ) (hrate : 0 < rate)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hw : ∀ j ∈ I, s j ≤ σ → |ω j t| ≤ W)
    (hD : ∀ j ∈ I, s j ≤ σ → ω j t ≠ 0 → D ≤ t - s j)
    (hY : ∀ j ∈ I, s j ≤ σ → SmoothSlice (Y j t))
    (hb : ∀ j ∈ I, s j ≤ σ → sliceNorm L d k 1 (Y j t) ≤
      ENNReal.ofReal (A * (τ * Real.exp (-(rate * (t-s j)))))) :
    SmoothSlice (prefixSolution L r₀ v a b I s ω Y σ t) ∧
    sliceNorm L d k 1 (prefixSolution L r₀ v a b I s ω Y σ t) ≤
      ENNReal.ofReal ((normCost k).toReal * A * W * (τ + rate⁻¹) *
        Real.exp (-(rate * max (t-σ) D))) := by
  let J := I.filter (fun j => s j ≤ σ)
  let Z (j : ι) := solution L (retained L r₀) (wavelength L) v a b σ (s j) (Y j t)
  let F (j : ι) := |ω j t| * (τ * Real.exp (-(rate * (t-s j))))
  have hf (j : ι) : 0 ≤ F j := by unfold F; positivity
  have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
  have htr (j : ι) (hj : j ∈ J) :
      SmoothSlice (Z j) ∧ sliceNorm L d k 1 (Z j) ≤ normCost k * sliceNorm L d k 1 (Y j t) := by
    obtain ⟨hi, hjσ⟩ := Finset.mem_filter.mp hj
    exact sliceNorm_solution hL hd hr hv.continuous hv.smooth hv.div
      (hs j hi hjσ) hσ hjσ hk le_rfl (hY j hi hjσ)
  have hz (j : ι) (hj : j ∈ J) := (htr j hj).1.smul (ω j t)
  have hz' := smoothSlice_sum J hz
  refine ⟨smooth_negative hz', ?_⟩
  rw [prefixSolution, sliceNorm_neg _ _ _ _ hz']
  refine (sliceNorm_sum_of_bounds L d k le_rfl
    (A := fun j => (normCost k).toReal * A * F j) hz
    (fun j _ => mul_nonneg (mul_nonneg hn hA) (hf j)) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro j hj
    obtain ⟨hi, hjσ⟩ := Finset.mem_filter.mp hj
    rw [sliceNorm_smul _ _ _ _ (htr j hj).1]
    refine (mul_le_mul_right ((htr j hj).2.trans
      (mul_le_mul_right (hb j hi hjσ) _)) _).trans_eq ?_
    unfold F
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (mul_nonneg hn hA),
      ENNReal.ofReal_mul hn, ENNReal.ofReal_toReal (normCost_finite k),
      ENNReal.ofReal_mul (abs_nonneg _)]
    ac_rfl
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (hsp.weighted_prefix (ω := fun j => ω j t) hτ hrate hW hw hD)
      (mul_nonneg hn hA)).trans_eq ?_
    ring

variable {c ν : ℝ}

/-- 无需统一选择各个原子的控制测度。这里 Y 的自变量是热终值，
s 是该原子的起点，R 是力和应力各自的总变差上界。 -/
def HeatImpulse (L d ν s R : ℝ) (Y : ℝ → Slice) : Prop :=
  ∃ (μ η : Measure Torus) (G : Slice) (M : TensorField),
    SFinite μ ∧ SFinite η ∧ Integrable G μ ∧ Integrable (tensorValue M) η ∧
    physicalPotential L d ν μ G = physicalStressPotential L d ν η M ∧
    (∫ x, ‖G x‖ ∂μ) ≤ R ∧ tensorMass η M ≤ R ∧
    Y = fun t => physicalPotential L d ν μ G (t-s)

def impulseConstant (hc : c < 1/4) (k : ℕ) := (heat_impulse_bounds hc k).choose

theorem impulseConstant_pos (hc : c < 1/4) (k : ℕ) : 0 < impulseConstant hc k :=
  (heat_impulse_bounds hc k).choose_spec.1

theorem HeatImpulse.bounds {s : ℝ} {Y : ℝ → Slice}
    (h : HeatImpulse L d ν s (A*τ) Y) (hc : c < 1/4) (k : ℕ)
    (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ ν*(t-s)) :
    SmoothSlice (Y t) ∧
    sliceNorm L d k 1 (Y t) ≤
      ENNReal.ofReal (impulseConstant hc k * A * d * sigma d *
        (τ * Real.exp (-(c / bandTime d ν * (t-s))))) ∧
    sliceNorm L d k ∞ (Y t) ≤
      ENNReal.ofReal (impulseConstant hc k * A / d^2 * sigma d *
        (τ * Real.exp (-(c / bandTime d ν * (t-s))))) := by
  obtain ⟨μ, η, G, M, _, _, hG, hM, he, hG', hM', rfl⟩ := h
  rw [bandTime, div_eq_mul_inv c, inv_div]
  exact ⟨smooth_physicalPotential hd hL _ _ hG,
    (heat_impulse_bounds hc k).choose_spec.2 hd hL ht hG hM he hG' hM'⟩

theorem bandTime_pos (hd : 0 < d) (hν : 0 < ν) : 0 < bandTime d ν :=
  div_pos (pow_pos hd _) hν

/-- 任意脉冲间距，带符号前缀在 L¹ 端点的精确离散余量为 τ + T₀/c。 -/
theorem TransportOn.prefix_heat_one (hv : TransportOn v a b) (hL : 0 < L)
    (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6) (hσ : σ ∈ Icc a b) (ht : σ ≤ t)
    (hs : ∀ j ∈ I, s j ≤ σ → s j ∈ Icc a b)
    (hτ : 0 < τ) (hsp : Spaced I s τ) (hc : 0 < c) (hc' : c < 1/4) (hν : 0 < ν)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hw : ∀ j ∈ I, s j ≤ σ → |ω j t| ≤ W)
    (hD : ∀ j ∈ I, s j ≤ σ → ω j t ≠ 0 → D ≤ t - s j)
    (hY : ∀ j ∈ I, s j ≤ σ → HeatImpulse L d ν (s j) (A*τ) (Y j)) :
    SmoothSlice (prefixSolution L r₀ v a b I s ω Y σ t) ∧
    sliceNorm L d k 1 (prefixSolution L r₀ v a b I s ω Y σ t) ≤
      ENNReal.ofReal ((normCost k).toReal * (impulseConstant hc' k * A * d * sigma d) * W *
        (τ + bandTime d ν / c) * Real.exp (-(c / bandTime d ν * max (t-σ) D))) := by
  have h (j : ι) (hj : j ∈ I) (hjσ : s j ≤ σ) := (hY j hj hjσ).bounds hc' k hd hL
    (mul_nonneg hν.le (sub_nonneg.mpr (hjσ.trans ht)))
  rw [← inv_div c]
  exact hv.prefix_one hL hd hr hk hσ hs hτ hsp (div_pos hc (bandTime_pos hd hν))
    (mul_nonneg (mul_nonneg (mul_nonneg (impulseConstant_pos hc' k).le hA) hd.le)
      (sigma_pos hd).le) hW hw hD (fun j hj hσ => (h j hj hσ).1)
      (fun j hj hσ => (h j hj hσ).2.1)


variable {B γ : ℝ}

theorem bandTime_scale (B d : ℝ) : bandTime d (√B)⁻¹ = √B * d^2 := by
  rw [bandTime, div_inv_eq_mul, mul_comm]

theorem spacing_heat_ratio (hB : 0 < B) (hd : 0 < d) :
    Scale.τ B / bandTime d (√B)⁻¹ = (B ^ 2)⁻¹ / d^2 := by
  rw [Scale.τ, bandTime_scale]
  have hs := Real.sqrt_pos.mpr hB
  field_simp
  rw [Real.sq_sqrt hB.le]

/-- 距离热时间的真实幂次余量，γ 可自由选取。 -/
theorem spacing_heat_margin (hB : 0 < B) (hd : B ^ (-γ) ≤ d) :
    Scale.τ B / bandTime d (√B)⁻¹ ≤ B ^ (2*γ - 2) := by
  have h := Real.rpow_pos_of_pos hB (-γ)
  rw [spacing_heat_ratio hB (h.trans_le hd)]
  refine (div_le_div_of_nonneg_left (by positivity) (pow_pos h _)
    (pow_le_pow_left₀ h.le hd 2)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hB.le, div_eq_mul_inv, ← Real.rpow_neg hB.le,
    Real.rpow_sub hB, Real.rpow_ofNat]
  norm_num
  rw [mul_comm, div_eq_mul_inv]
  ring_nf

theorem spacing_le_bandTime (hB : 1 ≤ B) (hγ : γ ≤ 1) (hd : B ^ (-γ) ≤ d) :
    Scale.τ B ≤ bandTime d (√B)⁻¹ := by
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hd' := (Real.rpow_pos_of_pos hB' _).trans_le hd
  exact (div_le_one (bandTime_pos hd' (by positivity))).mp
    ((spacing_heat_margin hB' hd).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hB (by linarith)))

/-- 取 ν = 1/√B 后的积分端点，保留采样间距的实际幂次。
在通常参数下 γ = 1/100，离散加项为 B^(−99/50)。 -/
theorem TransportOn.prefix_Aone (hv : TransportOn v a b) (hL : 0 < L)
    (hB : 0 < B) (hd : B ^ (-γ) ≤ d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hs : ∀ j ∈ I, s j ≤ σ → s j ∈ Icc a b)
    (hsp : Spaced I s (Scale.τ B)) (hc : 0 < c) (hc' : c < 1/4)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hw : ∀ j ∈ I, s j ≤ σ → |ω j t| ≤ W)
    (hY : ∀ j ∈ I, s j ≤ σ → HeatImpulse L d (√B)⁻¹ (s j) (A * Scale.τ B) (Y j)) :
    SmoothSlice (prefixSolution L r₀ v a b I s ω Y σ t) ∧
    sliceNorm L d k 1 (prefixSolution L r₀ v a b I s ω Y σ t) ≤
      ENNReal.ofReal ((normCost k).toReal * impulseConstant hc' k * A * W *
        (B ^ (2*γ - 2) + c⁻¹) * (√B * d^3 * sigma d) *
        Real.exp (-(c / bandTime d (√B)⁻¹ * (t-σ)))) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hν : 0 < (√B)⁻¹ := by positivity
  have hT := bandTime_pos hd' hν
  obtain ⟨hs', hb⟩ := hv.prefix_heat_one hL hd' hr hk hσ ht hs (Scale.τ_pos hB)
    hsp hc hc' hν hA hW hw (D := 0) (fun _ _ hj _ => sub_nonneg.mpr (hj.trans ht)) hY
  rw [max_eq_left (sub_nonneg.mpr ht)] at hb
  refine ⟨hs', hb.trans <| ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right ?_
    (Real.exp_pos _).le⟩
  have hm := (div_le_iff₀ hT).mp (spacing_heat_margin hB hd)
  have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
  have hcst := impulseConstant_pos hc' k
  have hsig := sigma_pos hd'
  refine (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (by positivity)).trans_eq ?_
  rw [bandTime_scale]
  ring

end CriticalNS.Damped
