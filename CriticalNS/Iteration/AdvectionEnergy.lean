module

public import CriticalNS.Iteration.AdvectionPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 能量误差不经过残差对偶算子。保留较小的单项系数，
再给可与两个残差范数共用的价格。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Scale
open scoped Real RealInnerProductSpace

variable {D R B C d h P Q P' Q' M : ℝ} {n : ℕ} {v w z : Slice}

theorem activeStress_ge_one (n : ℕ) : 1 ≤ layerStressCost n 13 17 := by
  have hb : 0 ≤ layerRatio n 17 := (by norm_num : (0:ℝ) ≤ 1/2).trans
    (layerRatio_mem n (by norm_num) (by norm_num)).1
  have hg := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17) 1
  have hh := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17) 2
  rw [layerStressCost,localStressCost]
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem AdvectionBase.energy_short_exact (V : AdvectionBase n D R B C v)
    (hR : 0 < R) (hr : R ≤ D/40)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z)
    (W : LocalizedBounds D h P' (Q' * bandMass B d) w)
    (he : w = leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    mixMass D univ v (w-z) ≤
      (innerOldCost C * advVelocity n * Q + (Q'+Q) * outerOldCost n C) * advLocal B R d := by
  have hD : 0 < D := by linarith
  have h₁ (x : Torus) (hx : layer n R 2 ≤ D * flatDist x 0) :
      ‖v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R :=
    (le_add_of_nonneg_right (mul_nonneg hR.le (norm_nonneg _))).trans (V.outer x hx)
  have h₂ (x : Torus) (hx : layer n R 2 ≤ D * flatDist x 0) :
      ‖spatialGradient D v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R / R :=
    (le_div_iff₀' hR).mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans (V.outer x hx))
  have ho := outerOldCost_nonneg n C
  have hW := (mix_outer n hD R V.smooth W.smooth W.mass W.gradientMass
    (by positivity) (by positivity) h₁ h₂).1
  refine (mixMass_diff D V.smooth Z.smooth W.smooth (measurable_mixInterior n D R)
    (mix_cover n D hR)).trans ?_
  exact (add_le_add (V.inner_exact hR hr Z W.smooth he).1
    (add_le_add hW (V.outer_exact hD hR Z).1)).trans_eq (by unfold advLocal; ring)

theorem AdvectionBase.energy_long_exact (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 0 < R)
    (Z : LocalizedBounds D d (P * bandPeak B d) Q z)
    (W : LocalizedBounds D h (P' * bandPeak B d) Q' w) :
    mixMass D univ v (w-z) ≤ localVelocityCost D R * (P'+P) * advLong B R d :=
  (mixMass_sub_le D univ V.smooth W.smooth Z.smooth).trans
    ((add_le_add (V.large_exact hD hR W).1 (V.large_exact hD hR Z).1).trans_eq (by ring))

theorem AdvectionBase.energy_short (V : AdvectionBase n D R B C v)
    (hR : 0 < R) (hr : R ≤ D/40) (hb : 0 < B) (hd : 0 < d)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q')
    (Z : VelocityBounds D d B P Q z) (W : LocalizedBand D R B d P' Q' w)
    (he : w = leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    2 * mixMass D univ v (w-z) ≤
      advInnerCost n C Q * advShort B R d + advOuterCost n C Q Q' * advFar B R d := by
  have hD : 0 < D := by linarith
  have Z' := band_unprojected hD hd hb hP hQ Z
  have W' := LocalizedBounds.mono W (lt_min hd hR) le_rfl
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hQ')
  have h := V.energy_short_exact hR hr Z' W' he
  have hl := advLocal_nonneg hb hR hd
  have hf : advLocal B R d ≤ advFar B R d :=
    le_mul_of_one_le_right hl (le_add_of_nonneg_right (inv_nonneg.mpr hd.le))
  have hs := activeStress_pos n
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc,mul_add,add_mul]
  refine add_le_add (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right
    (advDrift_nonneg hb R hd)) hl (advInnerCost_nonneg n C hQ)) ?_
  refine mul_le_mul (le_trans ?_ (le_max_left _ _)) hf hl (advOuterCost_nonneg n C hQ hQ')
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (le_mul_of_one_le_left hQ (by linarith)) _) (by norm_num))
    (outerOldCost_nonneg _ _)

theorem AdvectionBase.energy_long (V : AdvectionBase n D R B C v)
    (hR : 0 < R) (hr : R ≤ D/40) (hb : 0 < B) (hd : 0 < d)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (Z : VelocityBounds D d B P Q z) (W : LocalizedBand D R B d P' Q' w) :
    2 * mixMass D univ v (w-z) ≤ advLargeCost n D R P P' * advLong B R d := by
  have hD : 0 < D := by linarith
  have h := V.energy_long_exact hD hR (band_unprojected hD hd hb hP hQ Z) W
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc,← mul_assoc (2 : ℝ) (localVelocityCost D R)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) (advLong_nonneg hb R hd)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (le_mul_of_one_le_left hP (activeStress_ge_one n)) _)
    (mul_nonneg (by norm_num) (localVelocityCost_nonneg hR (by linarith)))

theorem locen {ι : Type*} [Fintype ι] (D : ℝ) (hv : SmoothSlice v)
    {Z W : ι → Slice} (hz : ∀ i, SmoothSlice (Z i)) (hw : ∀ i, SmoothSlice (W i)) :
    |∫ x, ⟪v x, (∑ i, W i) x⟫ ∂boxVolume D⁻¹| ≤
      |∫ x, ⟪v x, (∑ i, Z i) x⟫ ∂boxVolume D⁻¹| +
        ∑ i, mixMass D univ v (W i - Z i) := by
  have hi {F : ι → Slice} (h : ∀ i, SmoothSlice (F i)) (i : ι) :
      Integrable (fun x => ⟪v x, F i x⟫) (boxVolume D⁻¹) :=
    (hv.continuous.inner (𝕜 := ℝ) (h i).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he {F : ι → Slice} (h : ∀ i, SmoothSlice (F i)) :
      (∫ x, ⟪v x, (∑ i, F i) x⟫ ∂boxVolume D⁻¹) =
        ∑ i, ∫ x, ⟪v x, F i x⟫ ∂boxVolume D⁻¹ := by
    simp only [Finset.sum_apply,inner_sum]
    exact integral_finsetSum _ (fun i _ => hi h i)
  rw [he hw,he hz]
  have ht {x y e : ℝ} (h : |x-y| ≤ e) : |x| ≤ |y| + e := by
    have ha := abs_add_le y (x-y)
    rw [add_sub_cancel] at ha
    exact ha.trans (add_le_add_right h _)
  apply ht
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← integral_sub (hi hw i) (hi hz i),mixMass,Measure.restrict_univ,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_mixValue D hv ((hw i).sub (hz i)))
    (ae_of_all _ fun x => ?_)
  rw [← inner_sub_right]
  exact norm_inner_le_norm _ _

end CriticalNS.Fourier
