module

public import CriticalNS.Vortex.BogovskiiCoords
public import CriticalNS.Vortex.SliceMass
public import CriticalNS.Transport.HeatProjection
public import CriticalNS.Correction.PrefixEquation
import Mathlib.Tactic.Ring

/-! 截断乘法和梯度叉积共用的偏导乘法公式。
质量只在指定的闭球内对输入计费。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open Set MeasureTheory Bogovskii Chart

variable {χ : Torus → ℝ} {u : Slice} {r : ℝ}
variable {F : (Torus → ℝ) → Slice → Slice} {G : (Torus → ℝ) → Torus → ℝ}

structure CutRule (F : (Torus → ℝ) → Slice → Slice) (G : (Torus → ℝ) → Torus → ℝ) : Prop where
  smooth : ∀ {f v}, SmoothScalar f → SmoothSlice v → SmoothSlice (F f v)
  deriv : ∀ {f v}, SmoothScalar f → SmoothSlice v → ∀ i, partialSlice i (F f v) =
    F f (partialSlice i v) + F (partialX i f) v
  outside : ∀ {f b}, (∀ x, b < flatDist x 0 → f x = 0) → ∀ v x, b < flatDist x 0 → F f v x = 0
  norm : ∀ f v x, ‖F f v x‖ ≤ G f x * ‖v x‖
  nonneg : ∀ f x, 0 ≤ G f x

def cutoffMul (χ : Torus → ℝ) (u : Slice) : Slice := fun x => χ x • u x

theorem cutoffMul_rule : CutRule cutoffMul (fun f x => |f x|) where
  smooth hχ hu := fun i => ContDiff.mul hχ (hu i)
  deriv := by
    intro f v hf hv j
    ext x i
    change partialX j (fun x => f x * v x i) x =
      f x * partialX j (fun y => v y i) x + partialX j f x * v x i
    rw [partialX_mul hf (hv i),add_comm]
  outside hχ v x hx := by rw [cutoffMul,hχ x hx,zero_smul]
  norm f v x := by rw [cutoffMul,norm_smul,Real.norm_eq_abs]
  nonneg f x := abs_nonneg _

theorem cutoffCross_rule : CutRule cutoffCross (fun f x => ‖gradientX f x‖) where
  smooth := cutoffCross_smooth
  deriv := by
    intro f v hf hv j
    ext x i
    simp only [partialSlice_apply,cutoffCross_apply,Pi.add_apply,PiLp.add_apply]
    have hm (a b) : SmoothScalar (fun y => v y a * partialX b f y) :=
      ContDiff.mul (hv a) (hf.partialX b)
    simp only [partialX_sub (hm _ _) (hm _ _)]
    rw [partialX_mul (hv _) (hf.partialX _),partialX_mul (hv _) (hf.partialX _),
      partialX_comm hf j (i+1),partialX_comm hf j (i+2)]
    ring
  outside := cutoffCross_outside
  norm f v x := (norm_crossVec_le _ _).trans_eq (mul_comm _ _)
  nonneg f x := norm_nonneg _

theorem CutRule.leibniz (H : CutRule F G) (M : Slice → ℝ)
    (hplus : ∀ {v w}, SmoothSlice v → SmoothSlice w → M (v+w) ≤ M v + M w)
    (hχ : SmoothScalar χ) (hu : SmoothSlice u) (l : List Axis) (C : ℕ → ℕ → ℝ)
    (hterm : ∀ a b : List Axis, a.length + b.length = l.length →
      M (F (partials a χ) (partialsSlice b u)) ≤ C a.length b.length) :
    M (partialsSlice l (F χ u)) ≤ leibnizSum l.length C := by
  induction l using List.reverseRec generalizing χ u C with
  | nil =>
    rw [List.length_nil,leibnizSum_zero]
    exact hterm [] [] rfl
  | append_singleton l i ih =>
    have hc := hχ.partialX i
    have hv := smooth_partialSlice hu i
    rw [partialsSlice_append,partialsSlice_cons,partialsSlice_nil,H.deriv hχ hu,
      Damped.partialsSlice_add (H.smooth hχ hv) (H.smooth hc hu),
      List.length_append,List.length_singleton,leibnizSum_succ]
    refine le_trans (hplus (smooth_partialsSlice (H.smooth hχ hv) l)
      (smooth_partialsSlice (H.smooth hc hu) l)) (add_le_add ?_ ?_)
    · refine ih hχ hv (fun a b => C a (b+1)) ?_
      intro a b hab
      have h := hterm a (b++[i]) (by simp [← Nat.add_assoc,hab])
      rwa [partialsSlice_append,partialsSlice_cons,partialsSlice_nil,
        List.length_append,List.length_singleton] at h
    · refine ih hc hu (fun a b => C (a+1) b) ?_
      intro a b hab
      have h := hterm (a++[i]) b (by simp only [List.length_append,List.length_singleton]; omega)
      rwa [partials_append,partials_cons,partials_nil,List.length_append,List.length_singleton] at h

theorem CutRule.point (H : CutRule F G) (hχ : SmoothScalar χ) (hu : SmoothSlice u)
    (l : List Axis) (A N : ℕ → ℝ)
    (hA : ∀ a : List Axis, a.length ≤ l.length → ∀ x, G (partials a χ) x ≤ A a.length)
    (hN : ∀ b : List Axis, b.length ≤ l.length → ∀ x, ‖partialsSlice b u x‖ ≤ N b.length)
    (x : Torus) :
    ‖partialsSlice l (F χ u) x‖ ≤ leibnizSum l.length (fun a b => A a * N b) := by
  refine H.leibniz (fun v => ‖v x‖) (fun _ _ => norm_add_le _ _) hχ hu l _ ?_
  intro a b hab
  have ha := hA a (by omega) x
  exact (H.norm _ _ _).trans (mul_le_mul ha (hN b (by omega) x)
    (norm_nonneg _) ((H.nonneg _ _).trans ha))

theorem CutRule.mass (H : CutRule F G) (hχ : SmoothScalar χ)
    (hs : ∀ x, r < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (l : List Axis) (A N : ℕ → ℝ)
    (hA : ∀ a : List Axis, a.length ≤ l.length → ∀ x, G (partials a χ) x ≤ A a.length)
    (hN : ∀ b : List Axis, b.length ≤ l.length →
      (∫ x in {x | flatDist x 0 ≤ r}, ‖partialsSlice b u x‖ ∂dx) ≤ N b.length) :
    sliceMass l (F χ u) ≤ leibnizSum l.length (fun a b => A a * N b) := by
  have hplus : ∀ {v w : Slice}, SmoothSlice v → SmoothSlice w →
      (∫ x, ‖(v+w) x‖ ∂dx) ≤ (∫ x, ‖v x‖ ∂dx) + ∫ x, ‖w x‖ ∂dx := by
    intro v w hv hw
    rw [← integral_add hv.integrable.norm hw.integrable.norm]
    exact integral_mono (hv.add hw).integrable.norm (hv.integrable.norm.add hw.integrable.norm)
      (fun _ => norm_add_le _ _)
  refine H.leibniz (fun v => ∫ x, ‖v x‖ ∂dx) hplus hχ hu l _ ?_
  intro a b hab
  have hA₀ := (H.nonneg _ _).trans (hA a (by omega) 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hN b (by omega)) hA₀)
  have he : (∫ x in {x | flatDist x 0 ≤ r}, ‖F (partials a χ) (partialsSlice b u) x‖ ∂dx) =
      ∫ x, ‖F (partials a χ) (partialsSlice b u) x‖ ∂dx := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [H.outside (partials_outside hs a) _ _ (lt_of_not_ge hx),norm_zero]
  rw [← he,← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((smooth_partialsSlice hu b).integrable.norm.integrableOn.const_mul _)
    (ae_of_all _ fun x => (H.norm _ _ _).trans
      (mul_le_mul_of_nonneg_right (hA a (by omega) x) (norm_nonneg _)))

end CriticalNS.Fourier
