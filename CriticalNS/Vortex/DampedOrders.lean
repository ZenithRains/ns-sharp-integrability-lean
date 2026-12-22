module

public import CriticalNS.Vortex.DampedNormOps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 物理范数与归一化偏导分量

物理周期 L，波长 d，单位环面导数前的系数是 r=d/L。
L∞ 的几乎处处控制由连续性提升为每点控制，L¹ 的估计保留 L³。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {L d r C : ℝ} {f g : Slice} {k : ℕ} {l m : List Axis}

def scaledEntry (r : ℝ) (l : List Axis) (i : Axis) (f : Slice) (x : Torus) : ℝ :=
  r ^ l.length * partialsSlice l f x i

theorem smooth_scaledEntry (hf : SmoothSlice f) (r : ℝ) (l : List Axis) (i : Axis) :
    SmoothScalar (scaledEntry r l i f) :=
  contDiff_const.mul (smooth_partialsSlice hf l i)

theorem scaledEntry_smul (hf : SmoothSlice f) (r : ℝ) (l : List Axis) (i : Axis) (a : ℝ) :
    scaledEntry r l i (a • f) = a • scaledEntry r l i f := by
  funext x
  simp only [scaledEntry, partialsSlice_smul hf, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem scaledEntry_sub (hf : SmoothSlice f) (hg : SmoothSlice g)
    (r : ℝ) (l : List Axis) (i : Axis) :
    scaledEntry r l i (f-g) = scaledEntry r l i f - scaledEntry r l i g := by
  funext x
  simp only [scaledEntry, partialsSlice_sub hf hg, Pi.sub_apply, PiLp.sub_apply, mul_sub]

theorem scaledEntry_sum {ι : Type} {I : Finset ι} {F : ι → Slice}
    (hF : ∀ j ∈ I, SmoothSlice (F j)) (r : ℝ) (l : List Axis) (i : Axis) :
    scaledEntry r l i (∑ j ∈ I, F j) = ∑ j ∈ I, scaledEntry r l i (F j) := by
  funext x
  rw [← Finset.sum_coe_sort I, ← Finset.sum_coe_sort I (fun j => scaledEntry r l i (F j)),
    scaledEntry, partialsSlice_sum (V := fun j : I => F j) (fun j => hF j j.property)]
  simp only [Finset.sum_apply, scaledEntry, ← Finset.mul_sum]
  congr 1
  exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
    (fun j : I => partialsSlice l (F j) x) _

theorem partials_scaledEntry (hf : SmoothSlice f) (r : ℝ) (l m : List Axis)
    (i : Axis) (x : Torus) :
    partials m (scaledEntry r l i f) x = r ^ l.length * partialsSlice (m ++ l) f x i := by
  have hs : scaledEntry r l i f = fun x => (r ^ l.length • partialsSlice l f) x i := rfl
  rw [hs, ← partialsSlice_apply, partialsSlice_smul (smooth_partialsSlice hf l),
    partialsSlice_append]
  rfl

theorem weighted_partials_scaledEntry (hf : SmoothSlice f) (r : ℝ) (l m : List Axis)
    (i : Axis) (x : Torus) :
    r ^ m.length * partials m (scaledEntry r l i f) x = scaledEntry r (m ++ l) i f x := by
  rw [partials_scaledEntry hf, scaledEntry, List.length_append, pow_add, mul_assoc]

theorem scaledEntry_le_jetMass (r : ℝ) (hl : l.length ≤ k)
    (i : Axis) (f : Slice) (x : Torus) :
    |scaledEntry r l i f x| ≤ jetMass r k (fun j => partialsSlice j f) x := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ‖r ^ j.length • partialsSlice j f x‖)
    (fun _ _ => norm_nonneg _) (mem_words.mpr hl))
  exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (r ^ l.length • partialsSlice l f x) i)

theorem jetMass_le_top (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C) (x : Torus) :
    jetMass (d/L) k (fun l => partialsSlice l f) x ≤ C := by
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  let J := jetMass (d/L) k (fun l => partialsSlice l f)
  have hc : Continuous J :=
    continuous_finsetSum _ fun l _ => ((smooth_partialsSlice hf l).smul _).continuous.norm
  have h : (fun x => max (J x) C) =ᵐ[dx] (fun _ => C) := by
    filter_upwards [jetMass_ae_le_top (g := fun j => partialsSlice j f)
      (k := k) hL hd (fun j _ => (smooth_partialsSlice hf j).integrable)] with x hx
    exact max_eq_right ((ENNReal.ofReal_le_ofReal_iff hC).mp (hx.trans hb))
  exact max_eq_right_iff.mp (congrFun
    (Measure.eq_of_ae_eq h (hc.max continuous_const) continuous_const) x)

theorem scaledEntry_le_top (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C)
    (hl : l.length ≤ k) (i : Axis) (x : Torus) :
    |scaledEntry (d/L) l i f x| ≤ C :=
  (scaledEntry_le_jetMass _ hl _ _ _).trans (jetMass_le_top hL hd hf hC hb x)

theorem scaledEntry_le_one (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k 1 f ≤ ENNReal.ofReal C)
    (hl : l.length ≤ k) (i : Axis) :
    (∫ x, |scaledEntry (d/L) l i f x| ∂dx) ≤ C / L^3 := by
  have hi (j : List Axis) (_ : j ∈ words k) := (smooth_partialsSlice hf j).integrable
  have hi' : Integrable (scaledEntry (d/L) l i f) dx :=
    (smooth_scaledEntry hf _ _ _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [sliceNorm, physicalNorm_one_jetMass hL hd hi, ENNReal.ofReal_le_ofReal_iff hC] at hb
  rw [le_div_iff₀ (pow_pos hL _), mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (integral_mono hi'.abs (jetMass_integrable _ hi) (scaledEntry_le_jetMass _ hl i f))
    (pow_pos hL _).le).trans hb

theorem scaledEntry_partial_bound (hL : 0 < L) (hd : 0 < d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k ∞ f ≤ ENNReal.ofReal C)
    (hl : m.length + l.length ≤ k) (i : Axis) (x : Torus) :
    |partials m (scaledEntry (d/L) l i f) x| ≤ C / (d/L)^m.length := by
  rw [le_div_iff₀ (pow_pos (div_pos hd hL) _), mul_comm,
    ← abs_of_pos (pow_pos (div_pos hd hL) m.length), ← abs_mul,
    weighted_partials_scaledEntry hf]
  exact scaledEntry_le_top hL hd.le hf hC hb (by simpa only [List.length_append]) i x

theorem scaledEntry_partial_integral (hL : 0 < L) (hd : 0 < d) (hf : SmoothSlice f)
    (hC : 0 ≤ C) (hb : sliceNorm L d k 1 f ≤ ENNReal.ofReal C)
    (hl : m.length + l.length ≤ k) (i : Axis) :
    (∫ x, |partials m (scaledEntry (d/L) l i f) x| ∂dx) ≤ C / L^3 / (d/L)^m.length := by
  rw [le_div_iff₀ (pow_pos (div_pos hd hL) _), mul_comm, ← integral_const_mul]
  have hpow := pow_pos (div_pos hd hL) m.length
  have he (x : Torus) : (d/L)^m.length * |partials m (scaledEntry (d/L) l i f) x| =
      |scaledEntry (d/L) (m ++ l) i f x| := by
    rw [← weighted_partials_scaledEntry hf, abs_mul, abs_of_pos hpow]
  simp_rw [he]
  exact scaledEntry_le_one hL hd.le hf hC hb (by simpa only [List.length_append]) i

theorem norm_le_sqrt_three {z : Vec} (hC : 0 ≤ C) (h : ∀ i, |z i| ≤ C) :
    ‖z‖ ≤ √3 * C := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((Real.norm_eq_abs _).trans_le (h i)) 2))).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hC]
  norm_num

theorem sliceNorm_top_of_entries (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    (hC : 0 ≤ C)
    (hb : ∀ l ∈ words k, ∀ i x, |scaledEntry (d/L) l i f x| ≤ C) :
    sliceNorm L d k ∞ f ≤ ENNReal.ofReal ((words k).card * (√3 * C)) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine sliceNorm_top_of_orders L hd hf fun l hl x => ?_
  have h := norm_le_sqrt_three (z := (d/L)^l.length • partialsSlice l f x) hC (fun i => hb l hl i x)
  rw [physicalPartial, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_pow, div_eq_mul_inv, mul_assoc] at h
  exact h

end CriticalNS.Damped
