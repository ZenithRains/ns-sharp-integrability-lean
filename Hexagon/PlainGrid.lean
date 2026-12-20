module

public import Hexagon.OldGridScale
public import Hexagon.OldPulseSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 命题 2.1 的普通中心与历史项。第 437 行按每格至多 48 个中心计数，
相邻两格的扩大窗口可重叠。这允许每层同时有 96 个旧核。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {N n : ℕ} {d c C F H R : ℝ} {κ : Type} {I : Finset κ}
    {level : κ → Fin n} {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec}
    {Y : κ → Torus} {u y : Slice} {ι : Type} {J : Finset ℤ}
    {z : ↥J → OptionSpace ι} {t : ℝ} {X : GridIndex J → ℝ → Vec}

def GridSeparated (l b : ℝ) (z : ↥J → OptionSpace ι) (X : GridIndex J → ℝ → Vec) (t : ℝ) :=
  ∀ i ∈ openOrbits b z t, ∀ j ∈ openOrbits b z t, j ≠ i →
    l * separation b ≤ flatDist (scaledWrap l (X i t)) (scaledWrap l (X j t))

def ampFactor (c C : ℝ) := √(C/c)

def oldLog (l b c : ℝ) := 1 + max 0 (Real.log (b/(l*c)))

def logBase (d c : ℝ) := 3 + |Real.log d| + |Real.log c| + γ₁

theorem ampFactor_nonneg (c C : ℝ) : 0 ≤ ampFactor c C := Real.sqrt_nonneg _

theorem ampFactor_pos (hc : 0 < c) (hC : 0 < C) : 0 < ampFactor c C :=
  Real.sqrt_pos.mpr (div_pos hC hc)

theorem logBase_pos (d c : ℝ) : 0 < logBase d c := by
  have h := γ₁_pos
  unfold logBase
  positivity

theorem oldLog_ge (l b c : ℝ) : 1 ≤ oldLog l b c :=
  le_add_of_nonneg_right (le_max_left _ _)

/-- 按来源层保留实际尺度的对数。振幅不需时间导数估计。 -/
structure OldSmallAt (d c C : ℝ) (N n : ℕ) (I : Finset κ) (level : κ → Fin n)
    (r A : κ → ℝ) (K : κ → Hill.Kernel) (ξ : κ → Vec) : Prop where
  count : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 96
  radius : ∀ j ∈ I, 0 < r j ∧ L d γ₁ N n*r j ≤ 1/100 ∧ r j ≤ B N n^(-(9/20:ℝ))
  kernel : ∀ j ∈ I, (K j).rOut ≤ 1
  direction : ∀ j ∈ I, ‖ξ j‖ = 1
  amplitude : ∀ j ∈ I, |A j| * r j ≤ ampFactor c C * (B N (level j)/B N n) * √(B N n)
  log : ∀ j ∈ I, profileLog (L d γ₁ N n * r j) ≤ oldLog (L d γ₁ N (level j)) (B N (level j)) c

def OldSeparatedAt (d c C : ℝ) (N n : ℕ)
    (z : ↥J → OptionSpace ι) (X : GridIndex J → ℝ → Vec) (t : ℝ) (u v : Slice) : Prop :=
  ∃ (κ : Type) (I : Finset κ) (level : κ → Fin n) (r A : κ → ℝ)
      (K : κ → Hill.Kernel) (ξ : κ → Vec) (Y : κ → Torus),
    OldSmallAt d c C N n I level r A K ξ ∧
    u = v + ∑ i ∈ I, A i • profile (L d γ₁ N n) (r i) (K i) (ξ i) (Y i) ∧
    ∀ j ∈ openOrbits (B N n) z t, ∀ i ∈ I,
      L d γ₁ N n * separation (B N n) ≤ flatDist (scaledWrap (L d γ₁ N n) (X j t)) (Y i)

theorem OldSmallAt.smooth (h : OldSmallAt d c C N n I level r A K ξ) (hd : 0 < d)
    (Y : κ → Torus) :
    SmoothSlice (∑ j ∈ I, A j • profile (L d γ₁ N n) (r j) (K j) (ξ j) (Y j)) :=
  smoothSlice_sum I (smooth_wave_family (L_pos hd γ₁ N n)
    (fun j hj => (h.radius j hj).1) (fun j hj => (h.radius j hj).2.1) h.kernel ξ Y)

theorem OldSmallAt.solenoidal (h : OldSmallAt d c C N n I level r A K ξ) (hd : 0 < d)
    (Y : κ → Torus) :
    divergenceX (∑ j ∈ I, A j • profile (L d γ₁ N n) (r j) (K j) (ξ j) (Y j)) = 0 :=
  waves_solenoidal (L_pos hd γ₁ N n) (fun j hj => (h.radius j hj).1)
    (fun j hj => (h.radius j hj).2.1) h.kernel ξ Y A

end Hexagon.Positive.Plain
