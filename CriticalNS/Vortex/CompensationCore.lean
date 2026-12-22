module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Transport.PulseCore
public import CriticalNS.Foundation.Rotations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 将有限时间格上的补偿振幅接到物理增量的峰值下界。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

variable (pace : Pace)

open Set Filter
open scoped Topology ContDiff


open Scale Energy
open scoped Real

def orbitCount := Fintype.card Rotations.Gamma

theorem orbitCount_eq : orbitCount = 24 := Rotations.card_gamma

theorem orbitCount_pos : 0 < orbitCount := by rw [orbitCount_eq]; decide

theorem active_count {J : Finset ℤ} (s : ℝ) :
    (J.filter (fun j : ℤ => |s - j| ≤ 2/3)).card * (2 * orbitCount) ≤ 96 := by
  rw [orbitCount_eq]
  have h := two_windows (s := s) J
  omega

def CV : ℝ := 20 * π / 7
def coreFactor := coefficient orbitCount CV / 4

theorem CV_pos : 0 < CV := by unfold CV; positivity

theorem coreFactor_pos : 0 < coreFactor :=
  div_pos (coefficient_pos orbitCount_pos CV_pos) (by norm_num)

variable {b l C : ℝ}

theorem comparison_small (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ 1)
    (hc : 0 ≤ C) (hbig : 4*C ≤ b) : C * (l/b)^3 ≤ 1/4 := by
  have hb' : 0 < b := by linarith
  have h1 : 0 ≤ l/b := by positivity
  have h2 : l/b ≤ 1 := (div_le_one hb').mpr (hl'.trans hb)
  have h3 : (l/b)^3 ≤ l/b := pow_le_of_le_one h1 h2 (by decide)
  refine (mul_le_mul_of_nonneg_left h3 hc).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hb']
  linarith [mul_le_of_le_one_right hc hl']

theorem core_from_comparison {ξ y : Vec} {K : Hill.Kernel} {x z : Torus} {V : Vec}
    (hb : 4 ≤ b) (hl : 0 < l) (hl' : l ≤ 1) (hc : 0 ≤ C) (hbig : 4*C ≤ b)
    (hξ : ‖ξ‖ = 1) (hk : K.rOut = 1/b^4)
    (hx : flatDist x z ≤ l/b/4) (hy : ‖y‖ = flatDist x z / (l/b))
    (he : ‖V - Hill.average K (Hill.V ξ) y‖ ≤ C * (l/b)^3) : 3/2 ≤ ‖V‖ := by
  have hb' : (1:ℝ) ≤ b := by linarith
  have hb₀ : 0 < b := by linarith
  apply Hill.core_stable hξ _ _ (he.trans (comparison_small hb' hl hl' hc hbig))
  · rw [hk]
    exact one_div_le_one_div_of_le (by norm_num)
      (hb.trans (le_self_pow₀ hb' (by decide)))
  · rw [hy, div_le_iff₀ (by positivity : 0 < l/b)]
    linarith

theorem core_parameters {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      4 ≤ pace.B N n ∧ pace.L d g N n ≤ 1 ∧ 4*C ≤ pace.B N n ∧ 2*loss C/coreFactor ≤ pace.B N n := by
  have h : ∀ᶠ b : ℝ in atTop, 4 ≤ b ∧ d ≤ b ∧ 4*C ≤ b ∧ 2*loss C/coreFactor ≤ b :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  filter_upwards [pace.eventually_B h] with N hN
  intro n
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hN n
  exact ⟨h₁, (div_le_one (pace.B_pos _ _)).mpr ((pace.δ_le_start hd hg _ _).trans h₂), h₃, h₄⟩

/-- 每个非零补偿窗口中，任取一个旋转副本即可。其余副本也计入分离估计。 -/
theorem compensation_core {ι : Type*} [DecidableEq ι] {I : Finset ι}
    {A r : ι → ℝ} {X : ι → Torus} {W : ι → Slice} {z : Slice}
    {s e d η p : ℝ} {J : Finset ℤ}
    (hb : 1 ≤ b) (hl : 0 < l) (hc : 0 ≤ C) (hsize : 2*loss C/coreFactor ≤ b)
    (hη : 0 < η) (hs : η ≤ 1/16)
    (he : 1 ≤ e) (hd : min e 1 ≤ d) (hp : p ≤ 1/16) (hg : adjacent s ⊆ J)
    (hcount : I.card ≤ 96)
    (hamp : ∀ j ∈ I, 0 ≤ A j ∧ 0 < r j ∧ A j * r j ^ 3 ≤ C * τ b)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (X i) (X j))
    (ht : ∀ x, ∀ j ∈ I, ‖W j x‖ ≤ C * r j ^ 3 / (r j + flatDist x (X j)/l)^3)
    (hz : ∀ x, ‖z x‖ ≤ C)
    (hcomp : ∀ j ∈ J, let u := compAmp orbitCount CV (τ b) (fill η e d p) window s j
      0 < u → ∃ i ∈ I, A i = u ∧ ∀ x, flatDist x (X i) ≤ l/b/4 → 3/2 ≤ ‖W i x‖) :
    ∃ y : Torus, ∀ x, flatDist x y ≤ l/b/4 →
      coreFactor * (b^2/l) ≤ ‖packet b l I A W z x‖ := by
  have hb' : 0 < b := by linarith
  obtain ⟨j,hj,hA⟩ := comp_large orbitCount_pos CV_pos (τ_pos hb') window_nonneg
    (fun _ => window_pair) hη hs hd he hp hg
  have hpos := mul_pos coreFactor_pos (inv_pos.mpr (τ_pos hb'))
  obtain ⟨i,hi,heq,hcore⟩ := hcomp j hj (hpos.trans_le hA)
  exact ⟨X i, fun x hx => packet_lower hb hl hc coreFactor_pos hsize hcount hamp hi
    (heq.symm ▸ hA) (hsep i hi) (ht x) hx (hcore x hx) (hz x)⟩


end CriticalNS.Pulse
