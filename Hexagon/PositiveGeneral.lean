module

public import Hexagon.PositivePeriod
public import Hexagon.PositiveRepresentative
public import Hexagon.PositiveWindow
import Mathlib.Tactic.Positivity

/-!
# 任意时间窗和可积频带输入的引理 2.5

对连续输入恒等式在每个点成立。一般 L¹ 输入先取典范代表，并且在原场上
给出几乎处处恒等式。点态上界中使用物理坐标下的卷积。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped Pulse
open scoped Real ContDiff

variable {φ : ℝ → ℝ} {D d Q : ℝ} {H : TensorField}

/-- 允许 d 大于 D，包含零频。位移系数和质量系数都不依赖于 φ。 -/
theorem lemma_2_5_general (hφ : ContDiff ℝ ∞ φ) (hn : φ ≠ 0)
    (hs : tsupport φ ⊆ Ioo (-(1/4:ℝ)) (1/4)) (hb : ∀ s, φ s ∈ Icc (0:ℝ) 1)
    (hQ : 0 < Q) (hd : 0 < d) (hD : 0 < D)
    (hi : ∀ i j, Integrable (H i j) dx)
    (hsp : ∀ i j k, Q/d < ‖(2*π/D) • frequency k‖ → coeff (H i j) k = 0)
    (hsym : ∀ᵐ x ∂dx, ∀ i j, H i j x = H j i x) :
    let S := band (freqBall (d/D) (majorantRadius Q))
    let ℓ := travelLength Q d
    let ρ := pressurePart (d/D) Q H
    let μ := boxVolume D⁻¹
    0 < travel Q ∧ ρ ∈ S ∧ ∃ m : Dir → Torus → ℝ,
      (∀ e, m e ∈ S) ∧
      (∀ e x, 0 ≤ m e x ∧ m e x ≤ 6 * lowCost (2*π/Q) *
        (∫ y, physicalKernel D d (x-y) * ‖tensorValue H y‖ ∂μ)) ∧
      (∀ᵐ x ∂dx, ∀ i j, ∑ e, windowMean φ D ℓ e (m e) x * dyad e i j =
        H i j x + ρ x * Hill.axis i j) ∧
      ((∀ i j, Continuous (H i j)) → ∀ x i j,
        ∑ e, windowMean φ D ℓ e (m e) x * dyad e i j = H i j x + ρ x * Hill.axis i j) ∧
      (∑ e, ∫ x, |m e x| ∂μ) ≤ densityCost Q * tensorMass μ H := by
  intro S ℓ ρ μ
  have hh := div_pos hd hD
  obtain ⟨hG,hsG,he⟩ := spectral_matrix hh hi
    (fun i j k hk => hsp i j k ((spectrum_radius hd k).mp hk)) hsym
  obtain ⟨ht,_,m,hm,hp,hr,hM,_⟩ := lemma_2_5_window hφ.continuous hn
    (hs.trans Ioo_subset_Icc_self) hb hQ hd hD hG hsG
    (travelLength_pos Q hd).le (travelLength_short Q hd)
  obtain ⟨havg,hmass⟩ := spectral_congruence he hD (d/D)
  have htensor : Integrable (tensorValue H) dx := by
    apply (tensor_int hG).congr
    filter_upwards [he] with x hx
    exact PiLp.ext fun j => PiLp.ext fun i => hx i j
  have hρ : pressurePart (d/D) Q (spectralMatrix H) = ρ := by
    funext x
    simp only [ρ,pressurePart,majorant,havg]
  rw [hρ] at hr
  rw [hmass] at hM
  refine ⟨ht,pressure_mem hh Q _,m,hm,fun e x => ⟨(hp e x).1,?_⟩,?_,?_,hM⟩
  · rw [← physical_positiveAverage hD hd htensor,← havg]
    exact (hp e x).2
  · filter_upwards [he] with x hx
    intro i j
    rw [hr,hx]
  intro hc x i j
  have hei : spectralMatrix H i j =ᵐ[dx] H i j := he.mono (fun _ h => h i j)
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  rw [hr,Measure.eq_of_ae_eq hei (hG i j).1.continuous (hc i j)]

end Hexagon.Positive
