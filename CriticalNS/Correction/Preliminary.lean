module

public import Std

/-! Small independent checks for §§3–5. No PDE conclusion is assumed or declared. -/
open Std Lean.Grind
public section
namespace CriticalNS

/-- §3.2. With s free coefficients, group and protected row equations have
strictly fewer rows. The row mass comparison has been divided by Λ > 0. -/
theorem freeDirectionCount (s groups rows : Nat) (hs : 0 < s)
    (hg : 2 * groups ≤ s) (hr : rows = 0 ∨ 2 * rows < s) :
    groups + rows < s := by omega

section
variable {E : Type} [IntModule E]

/-- (3.15)–(3.17). The impulse is centered with the original mean.
B only has to be additive and to factor through the projection. -/
theorem midpointJump (P B : E → E)
    (add : ∀ x y, B (x + y) = B x + B y)
    (factor : ∀ x, B (P x) = B x)
    (source q mean : E) (balance : source + P mean = 0) :
    B (source + q) - B (q - mean) = 0 := by
  have hz := add 0 0
  have h0 : B 0 = 0 := by simp only [AddCommMonoid.add_zero] at hz; grind
  have h := add source (P mean)
  rw [balance, h0, factor] at h
  have hd := add (q - mean) mean
  rw [AddCommGroup.sub_add_cancel] at hd
  rw [add]
  grind

/-- (5.27). No commutativity or idempotence of the filters. -/
theorem orderedFilters (C S : E → E)
    (sub : ∀ x y, C (x - y) = C x - C y)
    (F target projected : E) (hF : C F = F) (hμ : C projected = projected) :
    F - C (S target) = C ((F - target) + (target - S target)) ∧
    S projected - C (S projected) =
      (S projected - projected) - C (S projected - projected) := by
  have : (F - target) + (target - S target) = F - S target := by grind
  rw [this, sub, hF, sub, hμ]
  grind
end

section
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R]

/-- §4.1. D is the old gap, θ is the *squared* cutoff, δ the next
energy scale. In the high branch no upper bound on D is needed. -/
theorem nominalGap (D θ δ κ κ₂ : R) (hδ : 0 ≤ δ) (hk : κ ≤ κ₂)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (branch : θ = 1 ∨ (κ * δ ≤ D ∧ D ≤ κ₂ * δ)) :
    κ * δ ≤ D - θ * (D - κ * δ) ∧ D - θ * (D - κ * δ) ≤ κ₂ * δ := by
  rcases branch with he | ⟨hl, hu⟩
  · have hm := OrderedRing.mul_le_mul_of_nonneg_right hk hδ
    rw [he]; grind
  · have h₁ : 0 ≤ (1 - θ) * (D - κ * δ) := OrderedRing.mul_nonneg (by grind) (by grind)
    have h₂ : 0 ≤ θ * (D - κ * δ) := OrderedRing.mul_nonneg hθ (by grind)
    grind

/-- §4.1. Both margins matter. Lower margin is κ−1, upper margin k−κ₂. -/
theorem actualGap (nominal error δ κ κ₂ k : R)
    (lo : κ * δ ≤ nominal) (hi : nominal ≤ κ₂ * δ)
    (loss : error ≤ (κ - 1) * δ) (gain : -(k - κ₂) * δ ≤ error) :
    δ ≤ nominal - error ∧ nominal - error ≤ k * δ := by grind

end
section
variable {R : Type} [CommRing R]
/-- §5.2. Tensor symmetrization without dividing by two. -/
theorem antisymmetry (C : Nat → Nat → Nat → R)
    (skew : ∀ i j k, C i j k = -C j i k) (i j k : Nat) :
    let T := fun i j k => C i j k - C j k i + C k i j
    T i j k + T i k j = 0 ∧ T i j k - T j i k = 2 * C i j k := by
  have h₁ := skew i j k
  have h₂ := skew j k i
  have h₃ := skew k i j
  dsimp
  grind
end
end CriticalNS
