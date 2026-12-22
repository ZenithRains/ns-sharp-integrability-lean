module

public import CriticalNS.Correction.PositionCost
public import CriticalNS.Vortex.PrimaryBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 物理坐标下起点截断的损失。允许连续的 [0,1] 截断，要求在近区恒等。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


variable {D d d₀ ρ Q : ℝ} {s : Set Torus} {F : TensorField}
    {χ : Torus → ℝ} {w : Dir → Torus → ℝ}

def clip (χ : Torus → ℝ) (w : Dir → Torus → ℝ) (e : Dir) (x : Torus) := χ x * w e x

def removed (D : ℝ) (χ : Torus → ℝ) (w : Dir → Torus → ℝ) :=
  ∑ e, ∫ x, |w e x - clip χ w e x| ∂boxVolume D⁻¹

theorem removed_nonneg (D : ℝ) (χ : Torus → ℝ) (w : Dir → Torus → ℝ) :
    0 ≤ removed D χ w :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _

theorem clip_mass (D : ℝ) (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hw : ∀ e, Continuous (w e)) :
    (∑ e, ∫ x, |clip χ w e x| ∂boxVolume D⁻¹) ≤ ∑ e, ∫ x, |w e x| ∂boxVolume D⁻¹ := by
  apply Finset.sum_le_sum
  intro e _
  refine integral_mono ((hχ.mul (hw e)).abs.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((hw e).abs.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) fun x => ?_
  simp only [clip,abs_mul,abs_of_nonneg (hc x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc x).2

theorem removed_le (D : ℝ) {h : ℝ} (hh : 0 < h)
    (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1)
    (hw : ∀ e, Continuous (w e))
    (hb : ∀ e x, 0 ≤ w e x ∧ w e x ≤ 6 * lowCost (2*π/Q) * positiveAverage h F x) :
    removed D χ w ≤ 54 * lowCost (2*π/Q) *
      (∫ x in s, positiveAverage h F x ∂boxVolume D⁻¹) := by
  have hpa := (positiveAverage_mem hh Q F).1.continuous
  let g := fun x => 6 * lowCost (2*π/Q) * positiveAverage h F x
  have hi : Integrable g (boxVolume D⁻¹) :=
    (continuous_const.mul hpa).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle (e : Dir) :
      (∫ x, |w e x - clip χ w e x| ∂boxVolume D⁻¹) ≤ ∫ x in s, g x ∂boxVolume D⁻¹ := by
    rw [← integral_indicator hs]
    refine integral_mono (((hw e).sub (hχ.mul (hw e))).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (hi.indicator hs) fun x => ?_
    unfold clip
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      have hp := (hb e x).1
      rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left hp (hc x).2))]
      exact (sub_le_self _ (mul_nonneg (hc x).1 hp)).trans (hb e x).2
    · simp [hx,hone x hx]
  refine (Finset.sum_le_sum (fun e _ => hle e)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, card_dir, nsmul_eq_mul, g,integral_const_mul]
  ring

theorem removed_band (hD : 0 < D) (h₀ : 1 ≤ d₀) (hr : 0 < ρ) (j : ℕ)
    (hF : Integrable (tensorValue F) dx) (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y)
    (hw : ∀ e, Continuous (w e)) (hb : ∀ e x, 0 ≤ w e x ∧
      w e x ≤ 6 * lowCost (2*π/2) * positiveAverage (wavelength d₀ j/D) (positionBand D d₀ j F) x) :
    removed D χ w / min (wavelength d₀ j) 1 ≤
      54 * lowCost (2*π/2) * (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F) *
        (wavelength d₀ j/d₀)^10 := by
  have h := zero_lt_one.trans_le h₀
  have hd := wavelength_pos h j
  have hl := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  have hp := positionCost_nonneg h.le hr
  have hm := tensorMass_nonneg (boxVolume D⁻¹) F
  rw [div_le_iff₀ (lt_min hd zero_lt_one)]
  refine (removed_le (Q := 2) D (div_pos hd hD) hχ hc hs hone hw hb).trans ?_
  refine (mul_le_mul_of_nonneg_left ((positionCost_band hD h hr hF hs hsep j).trans
    (mul_le_mul_of_nonneg_left (ratio_inv hd (wavelength_le h.le j) h₀)
      (mul_nonneg hp hm))) (by positivity : 0 ≤ 54 * lowCost (2*π/2))).trans_eq ?_
  ring


variable {n : ℕ} {m : Fin (n+1) → Dir → Torus → ℝ}

def lossRate (d₀ ρ : ℝ) :=
  54 * lowCost (2*π/2) * positionCost d₀ ρ * (1024/1023)

def weightedLoss (D : ℝ) {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (χ : Torus → ℝ) (m : ι → Dir → Torus → ℝ) :=
  ∑ b, removed D χ (m b) / min (d b) 1

theorem total_removed {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ b, 0 < d b)
    (D : ℝ) (χ : Torus → ℝ) (m : ι → Dir → Torus → ℝ) :
    (∑ b, removed D χ (m b)) ≤ weightedLoss D d χ m := by
  exact Finset.sum_le_sum fun b _ =>
    le_div_self (removed_nonneg _ _ _) (lt_min (hd b) zero_lt_one) (min_le_right _ _)

theorem weightedLoss_le (hD : 0 < D) (h₀ : 1 ≤ d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx) (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y)
    (hw : ∀ b e, Continuous (m b e)) (hb : ∀ b e x, 0 ≤ m b e x ∧
      m b e x ≤ 6 * lowCost (2*π/2) *
        positiveAverage (gridBand d₀ n b/D) (positionBand D d₀ b.val F) x) :
    weightedLoss D (gridBand d₀ n) χ m ≤ lossRate d₀ ρ * tensorMass (boxVolume D⁻¹) F := by
  have h := zero_lt_one.trans_le h₀
  have hl := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  have hp := positionCost_nonneg h.le hr
  have hm := tensorMass_nonneg (boxVolume D⁻¹) F
  unfold weightedLoss gridBand
  refine (Finset.sum_le_sum (s := Finset.univ) fun (b : Fin (n+1)) _ =>
    removed_band (w := m b) (F := F) hD h₀ hr b.val hF hχ hc hs hone hsep (hw b) (hb b)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_ratio h n) (by positivity :
    0 ≤ 54 * lowCost (2*π/2) * (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F))).trans_eq ?_
  unfold lossRate
  ring

end CriticalNS.Scheme
