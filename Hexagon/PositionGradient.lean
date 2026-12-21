module

public import Hexagon.CellPosition
public import Hexagon.LayerStress
public import Hexagon.UnitTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
位置密度去尾的梯度。加权 Bernstein 界使导数与原密度共用一个慢变包络。
积分时保留各带的空间尾，不引入最细波长倒数或频带个数。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped Radial
open scoped Real FourierTransform Topology ContDiff

variable {D d d₀ Q h A ρ R : ℝ} {n k : ℕ} {s : Set Torus} {F : TensorField}
  {χ f : Torus → ℝ} {w : Dir → Torus → ℝ} {m : Fin (k+1) → Dir → Torus → ℝ}

def gradientKernelCost (Q : ℝ) (p : ℕ) : Vec :=
  WithLp.toLp 2 fun i => Q * kernelMoment (derivsProfile [i] lowProfile) p

theorem gradient_bernstein {p : ℕ} (hh : 0 < h) (hQ : 1 ≤ Q)
    (hf : f ∈ band (freqBall h Q)) (hA : 0 ≤ A) (x : Torus)
    (hb : ∀ y, |f y| ≤ (1 + flatDist x y / h)^p * A) :
    h * ‖gradientX f x‖ ≤ ‖gradientKernelCost Q p‖ * A := by
  rw [← Real.norm_of_nonneg hh.le,← norm_smul, mul_comm _ A,← Real.norm_of_nonneg hA,
    ← norm_smul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have hq := (mem_freq_band hh).mp hf
  have he := weighted_bernstein_band hh hQ hq.1 hq.2 hA x hb [i]
  have hc := kernelMoment_nonneg (derivsProfile [i] lowProfile) p
  have hu := zero_le_one.trans hQ
  simp only [PiLp.smul_apply,gradientX,gradientKernelCost,smul_eq_mul,
    Real.norm_eq_abs,abs_mul,abs_of_pos hh,abs_of_nonneg hA,abs_of_nonneg hu,abs_of_nonneg hc]
  simpa only [List.length_cons,List.length_nil,zero_add,pow_one,partials_cons,partials_nil,
    mul_comm _ A] using he

theorem gradient_position_bound (hD : 0 < D) (hd : 0 < d) (hQ : 0 < Q)
    (hF : ∀ i j, F i j ∈ band (freqBall (d/D) Q))
    (hf : f ∈ band (freqBall (d/D) (majorantRadius Q)))
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 6 * lowCost (2*π/Q) * positiveAverage (d/D) F x)
    (x : Torus) :
    ‖D⁻¹ • gradientX f x‖ ≤ ‖gradientKernelCost (majorantRadius Q) 36‖ / d *
      (6 * lowCost (2*π/Q) * positiveAverage (d/D) F x) := by
  have hh := div_pos hd hD
  let A (x) := 6 * lowCost (2*π/Q) * positiveAverage (d/D) F x
  have ha (y) : 0 ≤ A y := (hb y).1.trans (hb y).2
  have hw (y) : |f y| ≤ (1 + flatDist x y / (d/D))^36 * A x := by
    rw [abs_of_nonneg (hb y).1]
    have hs := slow_convolution (actual_kernel.finite hh) (actual_kernel.kernel_slow hh)
      (tensor_int hF).norm (fun _ => norm_nonneg _) x y
    rw [one_mul] at hs
    refine (hb y).2.trans ((mul_le_mul_of_nonneg_left hs
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (lowCost_nonneg (by positivity)))).trans_eq ?_)
    exact mul_left_comm _ _ _
  have he := gradient_bernstein hh (majorantRadius_ge Q) hf (ha x) x hw
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hD.le),div_mul_eq_mul_div,le_div_iff₀ hd,
    mul_comm _ d, ← mul_assoc, ← div_eq_mul_inv]
  exact he

theorem removed_gradient_identity (hf : SmoothScalar f) (hχ : SmoothScalar χ)
    (D : ℝ) (x : Torus) :
    D⁻¹ • gradientX (fun y => f y - χ y * f y) x =
      (1-χ x) • (D⁻¹ • gradientX f x) - f x • (D⁻¹ • gradientX χ x) := by
  have hm : SmoothScalar (fun x => χ x * f x) := ContDiff.mul hχ hf
  ext i
  simp only [gradientX,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
    partialX_sub hf hm,partialX_mul hχ hf]
  ring

def removedGradient (D : ℝ) (χ : Torus → ℝ) (w : Dir → Torus → ℝ) :=
  ∑ e, ∫ x, ‖D⁻¹ • gradientX (fun y => w e y - clip χ w e y) x‖ ∂boxVolume D⁻¹

theorem removed_gradient_le (hD : 0 < D) (hd : 0 < d) (hQ : 0 < Q)
    (hF : ∀ i j, F i j ∈ band (freqBall (d/D) Q))
    (hχ : SmoothScalar χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hgrad : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ A)
    (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1 ∧ gradientX χ x = 0)
    (hw : ∀ e, w e ∈ band (freqBall (d/D) (majorantRadius Q)))
    (hb : ∀ e x, 0 ≤ w e x ∧ w e x ≤ 6 * lowCost (2*π/Q) * positiveAverage (d/D) F x) :
    removedGradient D χ w ≤
      (‖gradientKernelCost (majorantRadius Q) 36‖ / d + A) * (54 * lowCost (2*π/Q)) *
        (∫ x in s, positiveAverage (d/D) F x ∂boxVolume D⁻¹) := by
  let C := ‖gradientKernelCost (majorantRadius Q) 36‖ / d
  let M (x : Torus) := 6 * lowCost (2*π/Q) * positiveAverage (d/D) F x
  have hi : Integrable (fun x => (C+A) * M x) (boxVolume D⁻¹) :=
    ((continuous_const.mul (positiveAverage_mem (div_pos hd hD) Q F).1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  have he (e : Dir) :
      (∫ x, ‖D⁻¹ • gradientX (fun y => w e y - clip χ w e y) x‖ ∂boxVolume D⁻¹) ≤
        ∫ x in s, (C+A) * M x ∂boxVolume D⁻¹ := by
    have hf : SmoothScalar (w e) := (hw e).1
    have hm : SmoothScalar (fun x => w e x - χ x * w e x) := ContDiff.sub hf (ContDiff.mul hχ hf)
    have hsm := smooth_gradientX hm
    rw [← integral_indicator hs]
    refine integral_mono ((hsm.smul D⁻¹).continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (hi.indicator hs) (fun x => ?_)
    change ‖D⁻¹ • gradientX (fun y => w e y - χ y * w e y) x‖ ≤ _
    rw [removed_gradient_identity hf hχ]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx,add_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (hc x).2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hc x).1)).trans
          (gradient_position_bound hD hd hQ hF (hw e) (hb e) x)
      · rw [norm_smul,Real.norm_of_nonneg (hb e x).1,mul_comm]
        exact mul_le_mul (hgrad x) (hb e x).2 (hb e x).1 hA
    · simp [hx,(hone x hx).1,(hone x hx).2]
  refine (Finset.sum_le_sum (s := Finset.univ) fun e _ => he e).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,card_dir,nsmul_eq_mul]
  simp only [C,M,integral_const_mul]
  ring

theorem sum_ratio_eleven (h₀ : 0 < d₀) (k : ℕ) :
    (∑ j : Fin (k+1), (wavelength d₀ j.val / d₀)^11) ≤ 2048/2047 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (wavelength d₀ i/d₀)^11)]
  have h := sum_geometric_falling (by norm_num : (1:ℝ) < 2048)
    (fun i => pow_nonneg (div_nonneg (wavelength_pos h₀ i).le h₀.le) 11)
    (fun i => by rw [wavelength_succ]; ring) zero_le_one (J := Finset.range (k+1))
    (fun i _ => pow_le_one₀ (div_nonneg (wavelength_pos h₀ i).le h₀.le)
      ((div_le_one h₀).mpr (wavelength_le h₀.le i)))
  norm_num at h ⊢
  exact h

/-- 导数落在密度上时，(d/d₀)^11 变为 (d/d₀)^10 / d₀。
导数落在截断上时，保留原来的十一阶。 -/
def slopeLossRate (d₀ ρ A : ℝ) :=
  54 * lowCost (2*π/2) * positionCost d₀ ρ *
    (‖gradientKernelCost (majorantRadius 2) 36‖ / d₀ * (1024/1023) + A * (2048/2047))

theorem removed_gradient_sum (hD : 0 < D) (h₀ : 0 < d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx)
    (hχ : SmoothScalar χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hgrad : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ A)
    (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1 ∧ gradientX χ x = 0)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y)
    (hw : ∀ b e, m b e ∈ band (freqBall (gridBand d₀ k b/D) (majorantRadius 2)))
    (hb : ∀ b e x, 0 ≤ m b e x ∧ m b e x ≤ 6 * lowCost (2*π/2) *
      positiveAverage (gridBand d₀ k b/D) (positionBand D d₀ b.val F) x) :
    (∑ b, removedGradient D χ (m b)) ≤
      slopeLossRate d₀ ρ A * tensorMass (boxVolume D⁻¹) F := by
  let C := ‖gradientKernelCost (majorantRadius 2) 36‖
  let M := 54 * lowCost (2*π/2) * positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F
  have hl := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  have hp := positionCost_nonneg h₀.le hr
  have hm := tensorMass_nonneg (boxVolume D⁻¹) F
  have hM : 0 ≤ M := by unfold M; positivity
  have hC : 0 ≤ C := norm_nonneg _
  have hu (b : Fin (k+1)) : removedGradient D χ (m b) ≤
      M * (C/d₀ * (wavelength d₀ b.val/d₀)^10 + A * (wavelength d₀ b.val/d₀)^11) := by
    have hd := wavelength_pos h₀ b.val
    refine (removed_gradient_le hD hd zero_lt_two (positionBand_mem hD h₀ b.val F)
      hχ hc hA hgrad hs hone (hw b) (hb b)).trans
        ((mul_le_mul_of_nonneg_left (positionCost_band hD h₀ hr hF hs hsep b.val)
          (by positivity)).trans_eq ?_)
    unfold M C
    field_simp
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu j)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (sum_ratio h₀ k) (div_nonneg hC h₀.le))
    (mul_le_mul_of_nonneg_left (sum_ratio_eleven h₀ k) hA)) hM).trans_eq ?_
  unfold slopeLossRate M C
  ring

/-- 求总质量时无需先除以 d，故可直接用十一阶等比和。 -/
def massLossRate (d₀ ρ : ℝ) :=
  54 * lowCost (2*π/2) * positionCost d₀ ρ * (2048/2047)

theorem removed_mass_sum (hD : 0 < D) (h₀ : 0 < d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx)
    (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y)
    (hw : ∀ b e, Continuous (m b e))
    (hb : ∀ b e x, 0 ≤ m b e x ∧ m b e x ≤ 6 * lowCost (2*π/2) *
      positiveAverage (gridBand d₀ k b/D) (positionBand D d₀ b.val F) x) :
    (∑ b, removed D χ (m b)) ≤ massLossRate d₀ ρ * tensorMass (boxVolume D⁻¹) F := by
  have hl := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  have hp := positionCost_nonneg h₀.le hr
  have hm := tensorMass_nonneg (boxVolume D⁻¹) F
  have hu (b : Fin (k+1)) : removed D χ (m b) ≤
      54 * lowCost (2*π/2) * positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F *
        (wavelength d₀ b.val / d₀)^11 := by
    refine (removed_le (Q := 2) D (div_pos (wavelength_pos h₀ b.val) hD)
      hχ hc hs hone (hw b) (hb b)).trans
        ((mul_le_mul_of_nonneg_left (positionCost_band hD h₀ hr hF hs hsep b.val)
          (by positivity)).trans_eq ?_)
    ring
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => hu j).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_ratio_eleven h₀ k)
    (by positivity : 0 ≤ 54 * lowCost (2*π/2) * positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F)).trans_eq ?_
  rw [massLossRate,mul_right_comm]

/-- 公开式 (5.25)，实际层 4 与层 6 的间隙。质量和梯度都随距离至少十一阶衰减。 -/
theorem layer_removed_estimates (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (h₀ : 0 < d₀)
    (hF : Integrable (tensorValue F) dx)
    (hout : ∀ x, layer n R 4 / D < flatDist x 0 → tensorValue F x = 0)
    (hw : ∀ b e, m b e ∈ band (freqBall (gridBand d₀ k b/D) (majorantRadius 2)))
    (hb : ∀ b e x, 0 ≤ m b e x ∧ m b e x ≤ 6 * lowCost (2*π/2) *
      positiveAverage (gridBand d₀ k b/D) (positionBand D d₀ b.val F) x) :
    let χ := layerCut n D R 6 7
    let ρ := zeta n * R
    let M := tensorMass (boxVolume D⁻¹) F
    (∑ b, removed D χ (m b)) ≤ massLossRate d₀ ρ * M ∧
    (∑ b, removedGradient D χ (m b)) ≤ slopeLossRate d₀ ρ (layerCutCost n 6 7 1/R) * M := by
  intro χ ρ M
  have hd : 0 < D := by linarith
  have hr : 0 < ρ := mul_pos (zeta_pos n) hR
  let s := {x : Torus | layer n R 6 ≤ D * flatDist x 0}
  have hs : MeasurableSet s := (isClosed_le continuous_const
    (continuous_const.mul (continuous_flatDist 0))).measurableSet
  have hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D*flatDist x y := by
    intro x hx y hy
    have hy' : D * flatDist y 0 ≤ layer n R 4 := by
      rw [mul_comm, ← le_div_iff₀ hd]
      exact le_of_not_gt fun hgt => hy (hout _ hgt)
    convert layer_distance (i := 4) (j := 6) n hd hx hy' using 1
    unfold ρ
    ring
  have hi : (0:ℝ) ≤ 6 := by norm_num
  have hij : (6:ℝ) < 7 := by norm_num
  have hj : (7:ℝ) ≤ 20 := by norm_num
  have hχ := layerCut_smooth n hR hD hi hij hj
  have h1 (x : Torus) (hx : x ∉ s) : χ x = 1 ∧ gradientX χ x = 0 := by
    have he : flatDist x 0 < layer n R 6 / D := (lt_div_iff₀' hd).mpr (lt_of_not_ge hx)
    have hu (z : Torus) (hz : flatDist z 0 < layer n R 6 / D) : χ z = 1 :=
      layerCut_inside n hR hd hij z hz.le
    exact ⟨hu x he,gradientX_inside hu he⟩
  refine ⟨removed_mass_sum hd h₀ hr hF hχ.continuous (cutoff_mem _ _ _) hs
    (fun x hx => (h1 x hx).1) hsep (fun b e => (hw b e).1.continuous) hb,?_⟩
  exact removed_gradient_sum hd h₀ hr hF hχ (cutoff_mem _ _ _)
    (div_nonneg (layerCutCost_nonneg n hij 1) hR.le) (layerCut_gradient n hR hD hi hij hj)
    hs h1 hsep hw hb

end Hexagon.Positive
