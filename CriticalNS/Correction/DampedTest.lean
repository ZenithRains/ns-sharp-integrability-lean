module

public import CriticalNS.Correction.DampedAppliedPrefix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# 带限势的测试函数

势的每个空间偏导在固定点的每个分量都是一个公共有限频带测试函数。
利用旋度消去两个梯度修正，无须为每个时间选取可测的力代表。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {m : Freq → ℂ} {S : Finset Freq} {L d ℓ : ℝ} {G : Residual}

/-- 旋度差中 Leray 投影的两个二阶修正恰相同。 -/
theorem curl_order_symbol (m : Freq → ℂ) (i j k : Axis) :
    derivSymbol i (derivSymbol k (greenSymbol (derivSymbol j (greenSymbol m)))) =
    derivSymbol j (derivSymbol k (greenSymbol (derivSymbol i (greenSymbol m)))) := by
  funext n
  simp only [derivSymbol, greenSymbol]
  ring

theorem potential_derivative_test (hm : FiniteSymbol m)
    (hzero : m 0 = 0) (hs : ∀ k ∉ S, m (-k) = 0) (l : List Axis) (x : Torus) (i : Axis) :
    ∃ φ ∈ bandTests S, ∀ G : Residual, forceNorm G ≠ ∞ →
      partialsSlice l (vectorPotential (hm.residual G)) x i = G φ := by
  let n := derivsSymbol l m
  have hn := hm.derivs l
  have hv (j : Axis) : FiniteSymbol (derivSymbol j (greenSymbol n)) := hn.green.deriv j
  let φ (j k : Axis) := projectTest (kernelTest (derivSymbol j (greenSymbol n)) x k)
    ((hv j).smooth_kernelTest x k)
  have hφ (j k : Axis) : φ j k ∈ bandTests S := by
    apply kernelTest_band (hv j)
    intro a ha
    rw [derivSymbol, greenSymbol, show n (-a) = 0 from derivsSymbol_zero_at (hs a ha) l,
      zero_div, mul_zero]
  refine ⟨φ (i+1) (i+2) - φ (i+2) (i+1), (bandTests S).sub_mem (hφ _ _) (hφ _ _), ?_⟩
  intro G hG
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density hG
  have heval (j k : Axis) : G (φ j k) =
      scalarDensity (derivSymbol j (greenSymbol n)) μ (fun y => u y k) x +
      ∑ a, scalarDensity (derivSymbol k (derivSymbol a
        (greenSymbol (derivSymbol j (greenSymbol n))))) μ (fun y => u y a) x := by
    have hz : derivSymbol j (greenSymbol n) 0 = 0 := by simp [derivSymbol]
    change (hv j).residual G x k = _
    rw [(hv j).residual_of_force hz hu he, (hv j).leray_density_apply hz hu]
  rw [hm.residual_of_force hzero hu he, vectorPotential_leray (hm.smooth_vectorDensity hu),
    partialsSlice_potential (hm.smooth_vectorDensity hu), hm.partials_vectorDensity hu,
    hn.potential_density_apply hu, map_sub, heval, heval]
  · simp_rw [curl_order_symbol n (i+2) (i+1)]
    ring

def bandPotential (hd : 0 < d) (hL : 0 < L) (G : Residual) : Slice :=
  (L/L^3) • vectorPotential ((finite_bandSymbol (div_pos hd hL)).residual G)

theorem residualInput_self (hd : 0 < d) (hL : 0 < L) (ν s : ℝ) (G : Residual) :
    residualInput hd hL ν s G s = bandPotential hd hL G :=
  residualInput_at_time hd hL ν s G

theorem potential_at_zero (hd : 0 < d) (hL : 0 < L) (ν : ℝ) (G : Residual) :
    residualPotential hd hL ν G 0 = bandPotential hd hL G := by
  simpa only [residualInput, sub_self] using residualInput_self hd hL ν 0 G

theorem smooth_bandPotential (hd : 0 < d) (hL : 0 < L) (hG : forceNorm G ≠ ∞) :
    SmoothSlice (bandPotential hd hL G) := by
  rw [← potential_at_zero hd hL 0]
  exact smooth_residualPotential hd hL 0 0 hG

theorem curl_bandPotential (hd : 0 < d) (hL : 0 < L) (hG : forceNorm G ≠ ∞) :
    L⁻¹ • curlX (bandPotential hd hL G) = residualBand hd hL G := by
  rw [← potential_at_zero hd hL 0]
  exact residualPotential_initial_curl hd hL 0 hG

theorem bandPotential_test (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (l : List Axis) (x : Torus) (i : Axis) :
    ∃ φ ∈ bandTests (freqBall (ℓ/L) 2), ∀ G : Residual, forceNorm G ≠ ∞ →
      partialsSlice l (bandPotential hd hL G) x i = G φ := by
  have hm := finite_bandSymbol (div_pos hd hL)
  obtain ⟨φ,hφ,he⟩ := potential_derivative_test hm (bandSymbol_zero _) (band_outside hL hℓ hle) l x i
  refine ⟨(L/L^3) • φ, (bandTests _).smul_mem _ hφ, fun G hG => ?_⟩
  have hs := hm.smooth_residual_of_force (bandSymbol_zero _) hG
  rw [bandPotential, partialsSlice_smul (smooth_vectorPotential hs), Pi.smul_apply,
    PiLp.smul_apply, he G hG, map_smul]

theorem bandPotential_eq (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    {H : Residual} (he : ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), G φ = H φ) :
    bandPotential hd hL G = bandPotential hd hL H := by
  have hm := finite_bandSymbol (div_pos hd hL)
  have hc : hm.residual G = hm.residual H := by
    ext x i
    exact he _ (kernelTest_band hm (band_outside hL hℓ hle) x i)
  rw [bandPotential, bandPotential, hc]

theorem bandPotential_zero (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (he : ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), G φ = 0) : bandPotential hd hL G = 0 := by
  rw [← potential_at_zero hd hL 0]
  exact residualPotential_initial_zero hd hL 0 (band_centered hd hL hℓ hle he)

/-- 短原函数只有力的总变差控制。无需应力代表，也不借用 σ 收益。 -/
theorem exists_bandPotential_constant (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L d R : ℝ} (hd : 0 < d) (hL : 0 < L) {G : Residual}, 0 ≤ R →
      forceNorm G ≤ ENNReal.ofReal R →
      sliceNorm L d k 1 (bandPotential hd hL G) ≤ ENNReal.ofReal (C * (R*d)) ∧
      sliceNorm L d k ∞ (bandPotential hd hL G) ≤ ENNReal.ofReal (C * (R*(d^2)⁻¹)) := by
  choose C hC hc using fun j => physicalPotential_estimates (by norm_num : (0:ℝ) < 1/4) 0 j
  refine ⟨∑ l ∈ words k, C l.length, Finset.sum_pos (fun l _ => hC _) ⟨[], by simp⟩, ?_⟩
  intro L d R hd hL G hR hf
  obtain ⟨μ, _, _, u, hu, hmass, he⟩ := forceNorm_density (hf.trans_lt ENNReal.ofReal_lt_top).ne
  have hm := hmass.trans_le (ENNReal.toReal_le_of_le_ofReal hR hf)
  rw [← potential_at_zero hd hL 0, residualPotential_force hd hL 0 hu he,
    ← physicalMixed_zero L (physicalPotential L d 0 μ u) 0, Finset.sum_mul, Finset.sum_mul]
  have hs := smooth_physicalMixed_potential hd hL 0 0 hu 0 []
  have hb (l : List Axis) := hc l.length 0 le_rfl l rfl hd hL (by norm_num : (0:ℝ) ≤ 0*0) hu
  constructor
  · apply sliceNorm_one_of_orders hL hd.le hs
    intro l _
    rw [physicalPartial_mixed_potential hd hL 0 0 hu]
    have h := (hb l).1
    simp only [heatFactor, pow_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at h
    refine (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left hm (by have := hC l.length; positivity)))
      (pow_nonneg hd.le _)).trans_eq ?_
    field_simp
  · apply sliceNorm_top_of_orders L hd.le hs
    intro l _ x
    rw [physicalPartial_mixed_potential hd hL 0 0 hu]
    have h := (hb l).2 x
    simp only [heatFactor, pow_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at h
    refine (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left hm (by have := hC l.length; positivity)))
      (pow_nonneg hd.le _)).trans_eq ?_
    field_simp

def bandPotentialConstant (k : ℕ) := (exists_bandPotential_constant k).choose

theorem bandPotentialConstant_pos (k : ℕ) : 0 < bandPotentialConstant k :=
  (exists_bandPotential_constant k).choose_spec.1

theorem bandPotential_bound (k : ℕ) (hd : 0 < d) (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R)
    (hf : forceNorm G ≤ ENNReal.ofReal R) :
    sliceNorm L d k 1 (bandPotential hd hL G) ≤ ENNReal.ofReal (bandPotentialConstant k * (R*d)) ∧
    sliceNorm L d k ∞ (bandPotential hd hL G) ≤
      ENNReal.ofReal (bandPotentialConstant k * (R*(d^2)⁻¹)) :=
  (exists_bandPotential_constant k).choose_spec.2 hd hL hR hf

end CriticalNS.Damped
