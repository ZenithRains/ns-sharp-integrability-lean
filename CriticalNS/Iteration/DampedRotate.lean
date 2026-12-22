module

public import CriticalNS.Correction.DampedLipschitz
public import CriticalNS.Correction.RotatedMeasures
import Mathlib.Tactic.Positivity

/-!
# 带符号旋转与时间修正

把旋转作用在已构造的带上。任意阶有序偏导只发生符号变化和排列，
故整个 sliceNorm 对旋转不变，轨道平均不增加它。这里无需漂移或阻尼等变。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter Rotations
open scoped ENNReal NNReal RealInnerProductSpace

variable {L d B P Q : ℝ} {u f : Slice} {q : ℝ≥0∞}

def axisSign (g : Gamma) : List Axis → ℝ
  | [] => 1
  | j::l => axisSign g l * ((g.ε j : ℤ) : ℝ)

theorem norm_axisSign (g : Gamma) (l : List Axis) : ‖axisSign g l‖ = 1 := by
  induction l with
  | nil => simp [axisSign]
  | cons j l ih =>
    rw [axisSign,norm_mul,ih]
    rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp [h]

theorem partialsSlice_push (hu : SmoothSlice u) (g : Gamma) (l : List Axis) :
    partialsSlice l (push g u) = axisSign g l • push g (partialsSlice (l.map g.perm) u) := by
  induction l with
  | nil => simp [axisSign]
  | cons j l ih =>
    rw [partialsSlice_cons,ih,partialSlice_smul (smooth_push (smooth_partialsSlice hu _) _),
      List.map_cons,partialsSlice_cons,axisSign,mul_smul]
    funext x
    rw [Pi.smul_apply,partialSlice_push (smooth_partialsSlice hu _)]
    rfl

theorem physicalPartial_push (hu : SmoothSlice u) (g : Gamma) (L : ℝ) (l : List Axis) :
    physicalPartial L l (push g u) = axisSign g l • push g (physicalPartial L (l.map g.perm) u) := by
  simp only [physicalPartial,partialsSlice_push hu,List.length_map]
  rw [smul_comm]
  funext x
  simp only [Pi.smul_apply,push,map_smul]

theorem eLpNorm_push (hu : SmoothSlice u) (g : Gamma) (L : ℝ) (q : ℝ≥0∞) :
    eLpNorm (push g u) q (boxVolume L⁻¹) = eLpNorm u q (boxVolume L⁻¹) := by
  rw [← eLpNorm_comp_measurePreserving hu.continuous.aestronglyMeasurable
    (measurePreserving_box_act L g⁻¹)]
  exact eLpNorm_congr_norm_ae (smooth_push hu g).continuous.aestronglyMeasurable
    (hu.continuous.comp (continuous_act g⁻¹)).aestronglyMeasurable
    (ae_of_all _ fun _ => (rotate g).norm_map _)

theorem sliceNorm_push (hu : SmoothSlice u) (g : Gamma) (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) :
    sliceNorm L d k q (push g u) = sliceNorm L d k q u := by
  rw [sliceNorm_eq,sliceNorm_eq]
  refine Finset.sum_bij' (fun l _ => l.map g.perm) (fun l _ => l.map g.perm.symm)
    (by simp) (by simp) (by simp [Function.comp_def]) (by simp [Function.comp_def]) ?_
  intro l _
  rw [physicalPartial_push hu,eLpNorm_const_smul,← ofReal_norm,norm_axisSign,ENNReal.ofReal_one,
    one_mul,eLpNorm_push (show SmoothSlice (physicalPartial L (l.map g.perm) u) from
      (smooth_partialsSlice hu _).smul _),List.length_map]

theorem smooth_average (hu : SmoothSlice u) : SmoothSlice (average u) :=
  (smooth_orbit hu).smul _

theorem sliceNorm_average (hu : SmoothSlice u) (L d : ℝ) (k : ℕ) (hq : 1 ≤ q) :
    sliceNorm L d k q (average u) ≤ sliceNorm L d k q u := by
  rw [Rotations.average,sliceNorm_smul _ _ _ _ (smooth_orbit hu),orbit_eq_sum]
  refine (mul_le_mul_right (sliceNorm_sum_le L d k hq
    (J := Finset.univ) (fun g _ => smooth_push hu g)) _).trans_eq ?_
  simp only [sliceNorm_push hu,Finset.sum_const,Finset.card_univ,card_gamma,nsmul_eq_mul,
    abs_of_pos (by positivity : (0:ℝ) < (24:ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by positivity : (0:ℝ) < 24)]
  norm_num [← mul_assoc,ENNReal.inv_mul_cancel]

theorem PotentialBounds.average (h : PotentialBounds L d B P Q u) :
    PotentialBounds L d B P Q (Rotations.average u) :=
  ⟨smooth_average h.smooth,(sliceNorm_average h.smooth L d 3 le_top).trans h.top,
    (sliceNorm_average h.smooth L d 3 le_rfl).trans h.one⟩

def averageVelocity (V : Velocity) (t : ℝ) : Slice := Rotations.average (V t)

theorem partialsSlice_average (hu : SmoothSlice u) (l : List Axis) (x : Torus) :
    partialsSlice l (Rotations.average u) x =
      (24 : ℝ)⁻¹ • ∑ g : Gamma,
        axisSign g l • rotate g (partialsSlice (l.map g.perm) u (act g⁻¹ x)) := by
  rw [Rotations.average,partialsSlice_smul (smooth_orbit hu),orbit_eq_sum,
    partialsSlice_sum (fun g => smooth_push hu g),Pi.smul_apply,Finset.sum_apply]
  simp only [partialsSlice_push hu,Pi.smul_apply,push]

variable {a b : ℝ} {V H : Velocity}

theorem timePrimitive_average (hV : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hH : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (h : ∀ l x, TimePrimitive (fun t => partialsSlice l (V t) x)
      (fun t => partialsSlice l (H t) x) a b) (l : List Axis) (x : Torus) :
    TimePrimitive (fun t => partialsSlice l (averageVelocity V t) x)
      (fun t => partialsSlice l (averageVelocity H t) x) a b := by
  have hp (g : Gamma) := ((h (l.map g.perm) (act g⁻¹ x)).map
    (rotate g).toContinuousLinearEquiv.toContinuousLinearMap).smul (axisSign g l)
  refine ((TimePrimitive.sum (I := Finset.univ) (fun g _ => hp g)).smul (24 : ℝ)⁻¹).congr ?_ ?_
  · exact fun t ht => (partialsSlice_average (hV t ht) l x).symm
  exact hH.mono fun _ ht => (partialsSlice_average ht l x).symm

theorem TimeLipschitzOn.average (h : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) :
    TimeLipschitzOn (averageVelocity V) a b := by
  intro k
  obtain ⟨C,hC⟩ := h k
  refine ⟨C,fun l hl x => lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro t ht r hr
  rw [averageVelocity,averageVelocity,partialsSlice_average (hs t ht),partialsSlice_average (hs r hr),
    dist_eq_norm_sub,← smul_sub,← Finset.sum_sub_distrib,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  have he (g : Gamma) := (hC (l.map g.perm) (by simpa) (act g⁻¹ x)).dist_le_mul t ht r hr
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ => (C : ℝ) * dist t r) (fun g _ => ?_))
    (norm_nonneg _)).trans_eq ?_
  · rw [← smul_sub,← map_sub,norm_smul,norm_axisSign,one_mul,LinearIsometryEquiv.norm_map,
      ← dist_eq_norm_sub]
    exact he g
  simp only [Finset.sum_const,Finset.card_univ,card_gamma,nsmul_eq_mul,Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ) < (24:ℝ)⁻¹)]
  norm_num [← mul_assoc]

end CriticalNS.Damped
