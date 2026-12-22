module

public import CriticalNS.Transport.HillTravel
public import CriticalNS.Transport.HillLines
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! 引理 2.3 在无穷远处的逐点衰减。以下 C 的具体取值只用于证明可积性。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {x h ξ : Vec}

theorem cut_decay (x : Vec) (n : ℕ) : cut x ≤ 1 / R x ^ n := by
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [cut_inside hx, R_inside hx, one_pow, div_one]
    exact sub_le_self _ (sq_nonneg _)
  · rw [cut_outside hx]
    exact one_div_nonneg.mpr (pow_nonneg (R_pos _).le _)

theorem k_decay (x : Vec) (n : ℕ) : |k x| ≤ 4 / R x ^ n := by
  rw [abs_of_nonneg (k_nonneg x), k]
  have h := cut_decay x n
  have := R_pos x
  field_simp at h ⊢
  linarith

theorem dk_decay (x : Vec) (n : ℕ) : |dk x| ≤ 8 / R x ^ n := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [dk, ite_eq_left hx, R_inside hx]
    norm_num
  · rw [dk, ite_eq_right hx, abs_zero]
    have := R_pos x
    positivity

theorem a_decay (x : Vec) : |a x| ≤ 4 / R x ^ 3 := by
  have h := cut_decay x 3
  have h0 : 0 ≤ cut x := le_max_left _ _
  have := R_pos x
  rw [a, abs_le]
  field_simp at h
  have h₁ := mul_nonneg h0 (pow_nonneg this.le 3)
  constructor <;> field_simp <;> linarith

theorem b_decay (x : Vec) : |b x| ≤ 2 / R x ^ 5 := by
  have := R_pos x
  rw [b, abs_of_pos (by positivity)]
  field_simp
  norm_num

theorem db_decay (x : Vec) : |db x| ≤ 8 / R x ^ 7 := by
  have := R_pos x
  unfold db
  split
  · rw [abs_zero]; positivity
  · rw [abs_neg, abs_of_pos (by positivity)]
    field_simp
    norm_num

theorem z_le_R (hξ : ‖ξ‖ = 1) (x : Vec) : |z ξ x| ≤ R x :=
  (z_bound hξ x).trans (norm_le_R x)

theorem s_le_R_sq (hξ : ‖ξ‖ = 1) (x : Vec) : |s ξ x| ≤ R x ^ 2 := by
  have hs : 0 ≤ s ξ x := by rw [s_eq hξ]; exact sq_nonneg _
  rw [abs_of_nonneg hs, s]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_R x) _)

theorem V_decay (hξ : ‖ξ‖ = 1) (x : Vec) : ‖V ξ x‖ ≤ 6 / R x ^ 3 := by
  have hp := R_pos x
  have hz := z_le_R hξ x
  have hr := norm_le_R x
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hξ]
  calc
    _ ≤ 4 / R x ^ 3 * 1 + 2 / R x ^ 5 * R x * R x := by
      have ha := a_decay x
      have hb := b_decay x
      gcongr
    _ = _ := by field_simp; ring

theorem dV_decay (hξ : ‖ξ‖ = 1) (x : Vec) (hh : ‖h‖ = 1) :
    ‖dV ξ x h‖ ≤ 22 / R x ^ 4 := by
  have hp := R_pos x
  have hz := z_le_R hξ x
  have hr := norm_le_R x
  have h₁ : |⟪x, h⟫| ≤ R x := z_le_R hh x
  have h₂ : |⟪h, ξ⟫| ≤ 1 := by simpa only [z, hh] using z_bound hξ h
  have hk := dk_decay x 5
  have hb := b_decay x
  have hb' := db_decay x
  unfold dV
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, hξ, hh]
  have h₃ := abs_add_le (dk x) (b x)
  have h₄ := abs_add_le (db x * ⟪x, h⟫ * z ξ x) (b x * ⟪h, ξ⟫)
  simp only [abs_mul] at h₄
  calc
    _ ≤ (8 / R x ^ 5 + 2 / R x ^ 5) * R x * 1 +
        (2 / R x ^ 5 * R x * 1 +
        (8 / R x ^ 7 * R x * R x + 2 / R x ^ 5 * 1) * R x) := by
      have h₅ := h₃.trans (add_le_add hk hb)
      have h₆ : |db x * ⟪x, h⟫ * z ξ x + b x * ⟪h, ξ⟫| ≤
          8 / R x ^ 7 * R x * R x + 2 / R x ^ 5 * 1 := by
        refine h₄.trans ?_
        gcongr
      gcongr
    _ = _ := by field_simp; ring

theorem unit_coord (hξ : ‖ξ‖ = 1) (i : Axis) : |ξ i| ≤ 1 :=
  (coord_le ξ i).trans hξ.le

theorem q_decay (hξ : ‖ξ‖ = 1) (x : Vec) :
    |q ξ x| ≤ 28 / R x ^ 6 := by
  have hp := R_pos x
  have hv := V_decay hξ x
  have hk := k_decay x 6
  have hk' := k_decay x 8
  have hs := s_le_R_sq hξ x
  unfold q
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num)), abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  calc
    _ ≤ (6 / R x ^ 3) ^ 2 / 2 + 4 / R x ^ 6 +
        3 / 2 * (4 / R x ^ 8) * R x ^ 2 := by gcongr
    _ = _ := by field_simp; ring

theorem dq_decay (hξ : ‖ξ‖ = 1) (x : Vec) (hh : ‖h‖ = 1) :
    |dq ξ x h| ≤ 176 / R x ^ 7 := by
  have hp := R_pos x
  have h1 := (abs_real_inner_le_norm (V ξ x) (dV ξ x h)).trans
    (mul_le_mul (V_decay hξ x) (dV_decay hξ x hh) (norm_nonneg _) (by positivity))
  have hk := dk_decay x 8
  have hk' := dk_decay x 10
  have hk'' := k_decay x 8
  have hs := s_le_R_sq hξ x
  have hz := z_le_R hξ x
  have hx : |⟪x, h⟫| ≤ R x := z_le_R hh x
  have hu : |⟪h, ξ⟫| ≤ 1 := (z_bound hξ h).trans hh.le
  have hw : |2 * ⟪x, h⟫ - 2 * z ξ x * ⟪h, ξ⟫| ≤ 4 * R x := by
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ 2 * R x + 2 * R x * 1 := by gcongr
      _ = _ := by ring
  unfold dq
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_))
  simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
  calc
    _ ≤ 6 / R x ^ 3 * (22 / R x ^ 4) + 8 / R x ^ 8 * R x +
        3 / 2 * (8 / R x ^ 10 * R x) * R x ^ 2 +
        3 / 2 * (4 / R x ^ 8) * (4 * R x) := by gcongr
    _ = _ := by field_simp; ring

theorem flux_decay (hξ : ‖ξ‖ = 1) (i j : Axis) (x : Vec) :
    |flux ξ i j x| ≤ 68 / R x ^ 6 := by
  have hp := R_pos x
  have hv (l : Axis) := (coord_le (V ξ x) l).trans (V_decay hξ x)
  have hi : |input ξ x i| ≤ 4 / R x ^ 6 := by
    refine (coord_le (input ξ x) i).trans ?_
    rw [norm_input hξ]
    exact (le_abs_self _).trans (k_decay x 6)
  have h1 := hv i
  have h2 := hv j
  have h3 := unit_coord hξ j
  have h4 := q_decay hξ x
  have h5 := unit_coord (axis_norm i) j
  unfold flux
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ 6 / R x ^ 3 * (6 / R x ^ 3) + 4 / R x ^ 6 * 1 + 28 / R x ^ 6 * 1 := by gcongr
    _ = _ := by field_simp; ring

theorem dflux_decay (hξ : ‖ξ‖ = 1) (i j : Axis) (x : Vec) (hh : ‖h‖ = 1) :
    |dflux ξ i j x h| ≤ 448 / R x ^ 7 := by
  have hp := R_pos x
  have hv (l : Axis) := (coord_le (V ξ x) l).trans (V_decay hξ x)
  have hd (l : Axis) := (coord_le (dV ξ x h) l).trans (dV_decay hξ x hh)
  have h1 := hv i
  have h2 := hv j
  have h3 := hd i
  have h4 := hd j
  have h5 := unit_coord (axis_norm i) j
  have h6 := unit_coord hξ i
  have h7 := unit_coord hξ j
  have h8 := dk_decay x 8
  have h9 : |⟪x, h⟫| ≤ R x := z_le_R hh x
  have h10 := dq_decay hξ x hh
  unfold dflux
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
    ((add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_))
  simp only [abs_mul]
  calc
    _ ≤ 22 / R x ^ 4 * (6 / R x ^ 3) + 6 / R x ^ 3 * (22 / R x ^ 4) +
        8 / R x ^ 8 * R x * 1 * 1 + 176 / R x ^ 7 * 1 := by gcongr
    _ = _ := by field_simp; ring


theorem integrable_decay {F : Type*} [NormedAddCommGroup F] {f : Vec → F} {C : ℝ} {n : ℕ}
    (hn : 3 < n) (hc : 0 ≤ C) (hm : AEStronglyMeasurable f)
    (hf : ∀ x, ‖f x‖ ≤ C / R x ^ n) : Integrable f := by
  have hd : (Module.finrank ℝ Vec : ℝ) < (n : ℝ) := by
    simpa [Vec, Axis] using hn
  have hi : Integrable (fun x : Vec => (1 + ‖x‖) ^ (-(n : ℝ))) := integrable_one_add_norm hd
  refine (hi.const_mul (C * 2 ^ n)).mono' hm (ae_of_all _ fun x => (hf x).trans ?_)
  have h₀ : 0 < 1 + ‖x‖ := by positivity
  have he : 1 + ‖x‖ ≤ 2 * R x := by linarith [R_one x, norm_le_R x]
  rw [Real.rpow_neg h₀.le, Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (R_pos _) _) (pow_pos h₀ _)]
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le he n) hc

theorem dk_measurable : Measurable dk :=
  Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    measurable_const measurable_const

theorem db_measurable : Measurable db := by
  refine Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    measurable_const ?_
  exact (measurable_const.div (measurable_const.mul (R_continuous.measurable.pow_const 7))).neg

theorem dV_measurable (ξ h : Vec) : Measurable (fun x => dV ξ x h) := by
  have h1 := dk_measurable
  have h2 := db_measurable
  have h3 := b_continuous.measurable
  have h4 := (z_continuous ξ).measurable
  unfold dV
  fun_prop

theorem dq_measurable (ξ h : Vec) : Measurable (fun x => dq ξ x h) := by
  have h1 := dk_measurable
  have h2 := k_continuous.measurable
  have h3 := dV_measurable ξ h
  have h4 := (z_continuous ξ).measurable
  have h5 := (s_continuous ξ).measurable
  have h6 := (V_continuous ξ).measurable
  unfold dq
  fun_prop

theorem dflux_measurable (ξ h : Vec) (i j : Axis) : Measurable (fun x => dflux ξ i j x h) := by
  have h1 := dk_measurable
  have h2 (l : Axis) : Measurable (fun x => V ξ x l) :=
    (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous.measurable.comp (V_continuous ξ).measurable
  have h3 (l : Axis) : Measurable (fun x => dV ξ x h l) :=
    (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous.measurable.comp (dV_measurable ξ h)
  have h4 := dq_measurable ξ h
  have h5 : Measurable (fun x : Vec => ⟪x, h⟫) := (z_continuous h).measurable
  exact ((((h3 i).mul (h2 j)).add ((h2 i).mul (h3 j))).sub
    (((h1.mul h5).mul measurable_const).mul measurable_const)).sub (h4.mul measurable_const)

theorem input_integrable (ξ : Vec) : Integrable (input ξ) :=
  (input_continuous ξ).integrable_of_hasCompactSupport (input_compact ξ)

theorem V_sq_integrable (hξ : ‖ξ‖ = 1) : Integrable (fun x => ‖V ξ x‖ ^ 2) := by
  refine integrable_decay (n := 6) (C := 36) (by decide) (by norm_num)
    (((V_continuous ξ).norm.pow 2).aestronglyMeasurable) (fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (V_decay hξ x) 2).trans ?_
  rw [div_pow, ← pow_mul]
  norm_num

theorem V_memLp_two (hξ : ‖ξ‖ = 1) : MemLp (V ξ) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (V_continuous ξ).aestronglyMeasurable).mpr
    (V_sq_integrable hξ)

theorem q_integrable (hξ : ‖ξ‖ = 1) : Integrable (q ξ) :=
  integrable_decay (n := 6) (by decide) (by norm_num : (0 : ℝ) ≤ 28)
    (q_continuous ξ).aestronglyMeasurable (q_decay hξ)

theorem dV_integrable (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) : Integrable (fun x => dV ξ x h) :=
  integrable_decay (n := 4) (by decide) (by norm_num : (0 : ℝ) ≤ 22)
    (dV_measurable ξ h).aestronglyMeasurable (fun x => dV_decay hξ x hh)

theorem flux_integrable (hξ : ‖ξ‖ = 1) (i j : Axis) : Integrable (flux ξ i j) :=
  integrable_decay (n := 6) (by decide) (by norm_num : (0 : ℝ) ≤ 68)
    (flux_continuous ξ i j).aestronglyMeasurable (flux_decay hξ i j)

theorem dflux_integrable (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) (i j : Axis) :
    Integrable (fun x => dflux ξ i j x h) :=
  integrable_decay (n := 7) (by decide) (by norm_num : (0 : ℝ) ≤ 448)
    (dflux_measurable ξ h i j).aestronglyMeasurable (fun x => dflux_decay hξ i j x hh)


end CriticalNS.Hill
