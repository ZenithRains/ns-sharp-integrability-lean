module

public import CriticalNS.Iteration.GridCorrection
public import CriticalNS.Iteration.DampedAverage
import Mathlib.Tactic.Linarith

/-!
# 未投影理想脉冲的等变性

每个选项本身已含 24 个旋转。单格和全部窗口相加后仍对每个时刻等变，
并且对常向量场作用为零。此处不使用对选项概率的平均。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open CriticalNS.Fourier CriticalNS.Damped CriticalNS.Rotations Pulse Scale ChoiceSpace Set
open scoped ENNReal

variable {I : Finset ℤ} {X : Type} {ι : Type} {V : ↥I → X → ℝ → RawForce}
  {z : ↥I → X} {b D Q m₀ : ℝ} {d : ι → ℝ} {e g : ℝ → ℝ}

def rawImpulseSum (V : ↥I → X → ℝ → RawForce) (z : ↥I → X) (t : ℝ) : RawForce :=
  ∑ i : ↥I, V i (z i) t

theorem rawImpulse_project (V : ↥I → X → ℝ → RawForce) (z : ↥I → X) (t : ℝ) :
    projectForce (rawImpulseSum V z t) = impulseSum V z t := by
  ext φ
  rw [projectForce_apply,rawImpulseSum,LinearMap.sum_apply,impulseSum,LinearMap.sum_apply]
  rfl

theorem rawImpulse_equivariant {t : ℝ}
    (hV : ∀ i : ↥I, ∀ h, rawPush h (V i (z i) t) = V i (z i) t) (h : Gamma) :
    rawPush h (rawImpulseSum V z t) = rawImpulseSum V z t := by
  ext f
  change rawImpulseSum V z t (push h⁻¹ f) = rawImpulseSum V z t f
  rw [rawImpulseSum,LinearMap.sum_apply,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hV i h) f

theorem impulseSum_equivariant {t : ℝ}
    (hV : ∀ i : ↥I, ∀ h, rawPush h (V i (z i) t) = V i (z i) t) :
    EquivariantResidual (impulseSum V z t) := by
  intro h
  rw [← rawImpulse_project,← projectForce_push,rawImpulse_equivariant hV]

theorem rawCell_equivariant (j : ℤ) (o : OptionSpace ι) (t : ℝ) (h : Gamma) :
    rawPush h (rawCell D b Q m₀ d e g j o t) = rawCell D b Q m₀ d e g j o t :=
  rawOrbit_equivariant _ h

theorem rawCell_const (j : ℤ) (o : OptionSpace ι) (t : ℝ) (u : Vec) :
    rawCell D b Q m₀ d e g j o t (fun _ => u) = 0 := rawOrbit_const _ u

theorem rawCell_sum (I : Finset ℤ) (D b Q m₀ : ℝ) (d : ι → ℝ) (e g : ℝ → ℝ)
    (z : ↥I → OptionSpace ι) (t : ℝ) :
    let V := fun j : ↥I => rawCell D b Q m₀ d e g j
    (∀ h, rawPush h (rawImpulseSum V z t) = rawImpulseSum V z t) ∧
    (∀ u : Vec, rawImpulseSum V z t (fun _ => u) = 0) ∧
    EquivariantResidual (impulseSum V z t) := by
  intro V
  have he (i : ↥I) (h : Gamma) : rawPush h (V i (z i) t) = V i (z i) t :=
    rawCell_equivariant i (z i) t h
  refine ⟨rawImpulse_equivariant he,fun u => ?_,impulseSum_equivariant he⟩
  rw [rawImpulseSum,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => rawCell_const i (z i) t u

/-- 扩大窗口半长 2τ/3 时，任一点在左右各至多遇一个窗口。 -/
theorem active_window_count {s : ℤ → ℝ} (h : Spaced I s (τ b))
    (t : ℝ) {J : Finset ↥I}
    (hJ : ∀ j ∈ J, t ∈ Ioc (lowerEdge b (s j)) (upperEdge b (s j))) :
    J.card ≤ 2 := by
  have he (i : ↥I) (hi : i ∈ J) (j : ↥I) (hj : j ∈ J)
      (ha : s i ≤ t ∧ s j ≤ t ∨ ¬s i ≤ t ∧ ¬s j ≤ t) : i = j := by
    by_contra hne
    have h₀ := h i i.property j j.property (fun h => hne (Subtype.ext h))
    have h₁ := hJ i hi
    have h₂ := hJ j hj
    simp only [mem_Ioc,lowerEdge,upperEdge] at h₁ h₂
    have ht : 0 < τ b := by linarith
    apply (not_lt.mpr h₀)
    rcases ha with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  rw [← Finset.card_filter_add_card_filter_not (s := J) (fun j => s j ≤ t)]
  apply Nat.add_le_add (show (J.filter fun j : ↥I => s j ≤ t).card ≤ 1 from ?_)
    (show (J.filter fun j : ↥I => ¬s j ≤ t).card ≤ 1 from ?_)
  · exact Finset.card_le_one.mpr fun i hi j hj =>
      he i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
        (Or.inl ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩)
  exact Finset.card_le_one.mpr fun i hi j hj =>
    he i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
      (Or.inr ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩)

/-- 逐时的投影前作用总量及其投影力范数，共用同一个常数。 -/
theorem rawImpulseSum_bound {s : ℤ → ℝ} {A : ℝ} {G : ↥I → Residual}
    (h : Spaced I s (τ b)) (hA : 0 ≤ A)
    (hr : ∀ i : ↥I, RawImpulse (lowerEdge b (s i)) (upperEdge b (s i)) A (V i (z i)) (G i))
    (t : ℝ) :
    (∀ f : Slice, (∀ x, ‖f x‖ ≤ 1) → |rawImpulseSum V z t f| ≤ 2*A) ∧
    forceNorm (impulseSum V z t) ≤ ENNReal.ofReal (2*A) := by
  classical
  have he (f : Slice) (hf : ∀ x, ‖f x‖ ≤ 1) : |rawImpulseSum V z t f| ≤ 2*A := by
    let J := Finset.univ.filter fun i : ↥I => V i (z i) t f ≠ 0
    have hj : J.card ≤ 2 := active_window_count h t (fun i hi => by
      by_contra ht
      exact (Finset.mem_filter.mp hi).2 (by rw [(hr i).supported t ht]; rfl))
    rw [rawImpulseSum,LinearMap.sum_apply,← Finset.sum_filter_ne_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => (hr i).mass t f hf).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hA
  refine ⟨he,?_⟩
  rw [← rawImpulse_project]
  exact (forceNorm_le_iff (mul_nonneg zero_le_two hA)).mpr fun φ hφ => he φ.val hφ

end CriticalNS.Scheme
