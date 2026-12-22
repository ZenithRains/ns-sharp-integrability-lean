module

public import CriticalNS.Transport.ProjectionKernel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
任意光滑环带符号的投影和向量势估计。核的 L¹ 常数只依赖符号、
严格衰减率和导数，逐点界保留频率计数、坐标求和与精确幂次。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real ContDiff

/-- i 阶时间、j 阶空间导数与热衰减集中的因子。 -/
def heatFactor (r b t c : ℝ) (i j : ℕ) : ℝ :=
  |b|^i * Real.exp (-(c * (b*t))) / r^j

variable {χ : Vec → ℂ} {m : (Axis → ℤ) → ℂ} {r b t A c M : ℝ}

theorem heatFactor_nonneg (hr : 0 ≤ r) (b t c : ℝ) (i j : ℕ) :
    0 ≤ heatFactor r b t c i j := by
  unfold heatFactor
  positivity

theorem heatFactor_green_one (hr : 0 < r) (b t c : ℝ) (i j : ℕ) :
    r^2 * heatFactor r b t c i (j+1) = r * heatFactor r b t c i j := by
  unfold heatFactor
  rw [pow_succ]
  field_simp
  ring

theorem heatFactor_green_two (hr : 0 < r) (b t c : ℝ) (i j : ℕ) :
    r^2 * heatFactor r b t c i (j+2) = heatFactor r b t c i j := by
  unfold heatFactor
  rw [pow_add]
  field_simp

theorem AnnularSupport.kernel_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      (∫ x, |kernel (mixedHeatSymbol r b t i js m) x| ∂dx)
        ≤ C * |A| * heatFactor r b t c i js.length := by
  obtain ⟨C, hC, hb⟩ := h.exists_mixed_L1 hχ hc i js
  refine ⟨C, hC, ?_⟩
  intro r b t A m hm hr ht hs
  refine (hb hm hr ht hs).trans_eq ?_
  unfold heatFactor
  ring

theorem AnnularSupport.potential_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      (∫ x, potentialMajorant (mixedHeatSymbol r b t i js m) x ∂dx)
        ≤ C * |A| * r * heatFactor r b t c i js.length := by
  choose C hC hb using fun j : Axis => h.green.kernel_L1 (smooth_greenProfile hχ h) hc i (j :: js)
  refine ⟨∑ j, C j, Finset.sum_pos (fun j _ => hC j) Finset.univ_nonempty, ?_⟩
  intro r b t A m hm hr ht hs
  rw [hm.integral_potentialMajorant]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (hb j hm.green hr ht (greenSymbol_eq hr hs)).trans_eq ?_
  rw [List.length_cons, abs_mul, abs_of_nonneg (sq_nonneg r), ← mul_assoc,
    mul_assoc (C j * |A|), heatFactor_green_one hr, ← mul_assoc (C j * |A|)]

theorem AnnularSupport.leray_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      (∫ x, lerayMajorant (mixedHeatSymbol r b t i js m) x ∂dx)
        ≤ C * |A| * heatFactor r b t c i js.length := by
  obtain ⟨C, hC, hb⟩ := h.kernel_L1 hχ hc i js
  choose K hK he using fun j l : Axis =>
    h.green.kernel_L1 (smooth_greenProfile hχ h) hc i (j :: l :: js)
  refine ⟨C + ∑ j, ∑ l, K j l, add_pos_of_pos_of_nonneg hC
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => (hK j l).le), ?_⟩
  intro r b t A m hm hr ht hs
  rw [hm.integral_lerayMajorant, add_mul, add_mul]
  refine add_le_add (hb hm hr ht hs) ?_
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
    (he j l hm.green hr ht (greenSymbol_eq hr hs)).trans_eq ?_
  rw [List.length_cons, List.length_cons, abs_mul, abs_of_nonneg (sq_nonneg r),
    ← mul_assoc, mul_assoc (K j l * |A|), heatFactor_green_two hr]



theorem FiniteSymbol.kernel_LInf (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) (hb : ∀ ξ, ‖derivsProfile js (timeProfile i χ) ξ‖ ≤ M)
    (x : Torus) :
    |kernel (mixedHeatSymbol r b t i js m) x| ≤
      (3/(π*r))^3 * M * |A| * heatFactor r b t (1/4) i js.length := by
  refine (hm.abs_kernel_mixed h hr ht hs i js hb x).trans_eq ?_
  unfold heatFactor
  rw [show b*t/4 = 1/4 * (b*t) by ring]
  ring

theorem FiniteSymbol.potential_LInf (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (x : Torus) :
    potentialMajorant (mixedHeatSymbol r b t i js m) x ≤
      3 * (3/(π*r))^3 * (2 ^ (js.length + 2*i - 1 + (1 - (js.length + 2*i))) * M) *
      |A| * r * heatFactor r b t (1/4) i js.length := by
  let C := (3/(π*r))^3 * (2 ^ (js.length + 2*i - 1 + (1 - (js.length + 2*i))) * M)
  rw [potentialMajorant_mixed]
  calc
    _ ≤ ∑ _ : Axis, C * |A| * r * heatFactor r b t (1/4) i js.length := by
      refine Finset.sum_le_sum fun j _ =>
        (hm.green.kernel_LInf h.green hr ht (greenSymbol_eq hr hs)
          i (j :: js) (h.derivs_time_green_bound hb i (j :: js)) x).trans_eq ?_
      rw [List.length_cons, show js.length + 1 + 2*i - 2 + (2 - (js.length + 1 + 2*i)) =
        js.length + 2*i - 1 + (1 - (js.length + 2*i)) by omega, abs_mul, abs_of_nonneg (sq_nonneg r)]
      change C * (|A| * r^2) * _ = _
      rw [← mul_assoc, mul_assoc (C * |A|), heatFactor_green_one hr, ← mul_assoc (C * |A|)]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold C
      push_cast
      ring

theorem FiniteSymbol.leray_LInf (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (x : Torus) :
    lerayMajorant (mixedHeatSymbol r b t i js m) x ≤
      10 * (3/(π*r))^3 * (2 ^ (js.length + 2*i) * M) *
      |A| * heatFactor r b t (1/4) i js.length := by
  let C := (3/(π*r))^3 * (2 ^ (js.length + 2*i) * M)
  let B := C * |A| * heatFactor r b t (1/4) i js.length
  rw [lerayMajorant_mixed]
  calc
    _ ≤ B + ∑ _ : Axis, ∑ _ : Axis, B := by
      refine add_le_add (hm.kernel_LInf h hr ht hs i js (h.derivs_time_bound hb i js) x)
        (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
          (hm.green.kernel_LInf h.green hr ht (greenSymbol_eq hr hs)
            i (j :: l :: js) (h.derivs_time_green_bound hb i (j :: l :: js)) x).trans_eq ?_)
      rw [List.length_cons, List.length_cons,
        show js.length + 1 + 1 + 2*i - 2 + (2 - (js.length + 1 + 1 + 2*i)) =
          js.length + 2*i by omega, abs_mul, abs_of_nonneg (sq_nonneg r)]
      change C * (|A| * r^2) * _ = C * |A| * _
      rw [← mul_assoc, mul_assoc (C * |A|), heatFactor_green_two hr]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Axis, Fintype.card_fin, nsmul_eq_mul, B, C]
      push_cast
      ring


theorem heatFactor_scale (d D b t c : ℝ) (i j : ℕ) :
    heatFactor (d/D) b t c i j = D^j * heatFactor d b t c i j := by
  unfold heatFactor
  rw [div_pow, div_div_eq_mul_div, mul_comm _ (D^j), mul_div_assoc]

theorem heatFactor_succ (d b t c : ℝ) (i j : ℕ) :
    heatFactor d b t c i (j+1) = heatFactor d b t c i j / d := by
  unfold heatFactor
  rw [pow_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

def bandTime (d ν : ℝ) : ℝ := d^2/ν

theorem heatFactor_bandTime (d ν t c : ℝ) (hν : 0 ≤ ν) (i j : ℕ) :
    heatFactor d (ν/d^2) t c i j =
      (bandTime d ν)⁻¹ ^ i * Real.exp (-(c * (t / bandTime d ν))) / d^j := by
  unfold heatFactor bandTime
  rw [abs_of_nonneg (div_nonneg hν (sq_nonneg d)), div_eq_mul_inv t, inv_div, mul_comm t]

/-- 有限阶坐标和时间导数共用一个常数，不改变每一项的尺度。 -/
theorem uniform_derivative_constants {P : ℕ → List Axis → ℝ → Prop}
    (hp : ∀ i js, Monotone (P i js)) (h : ∀ i js, ∃ C > (0:ℝ), P i js C) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j → P i js C := by
  choose K _ hK using h
  let S := Fin (n+1) × {l : List Axis // l.length = j}
  let _ : Finite {l : List Axis // l.length = j} := inferInstanceAs (Finite (List.Vector Axis j))
  obtain ⟨B, hB⟩ := (Set.finite_range (fun s : S => K s.1 s.2.val)).bddAbove
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro i hi js hj
  have hle : K i js ≤ B := hB (Set.mem_range_self (f := fun s : S => K s.1 s.2.val)
    (⟨i, Nat.lt_succ_of_le hi⟩, ⟨js, hj⟩))
  exact hp i js (hle.trans (le_max_left _ _)) (hK i js)

end CriticalNS.Fourier
