module

public import Hexagon.RadialJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 固定剖面的径向截断。在半径 a、宽度 b 的过渡带上逐阶提取 b⁻ᵏ。
只用 a≥b>0，不要求 a/b 有上界。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


variable {a b : ℝ}

def shell (a b : ℝ) (x : Vec) := profile ((‖x‖-a)/b)

theorem shell_mem (a b : ℝ) (x : Vec) : shell a b x ∈ Icc (0:ℝ) 1 := profile_mem _

theorem shell_one (hb : 0 < b) {x : Vec} (hx : ‖x‖ ≤ a) : shell a b x = 1 := by
  simp [shell,profile,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hb.le)]

theorem shell_zero (hb : 0 < b) {x : Vec} (hx : a+b ≤ ‖x‖) : shell a b x = 0 := by
  simp [shell,profile,Real.smoothTransition.one_of_one_le ((one_le_div hb).mpr (by linarith : b ≤ ‖x‖-a))]

theorem shell_support (hb : 0 < b) : tsupport (shell a b) ⊆ closedBall 0 (a+b) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun hn => hx (shell_zero hb hn.le)

theorem shell_germ (hb : 0 < b) {x : Vec} (hx : ‖x‖ < a) :
    shell a b =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact shell_one hb (le_of_lt hy)

theorem shell_smooth (ha : 0 < a) (hb : 0 < b) : ContDiff ℝ ∞ (shell a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (shell_germ hb (by simpa using ha : ‖(0:Vec)‖ < a))
  exact profile_smooth.contDiffAt.comp x (((contDiffAt_norm ℝ hx).sub contDiffAt_const).div_const b)

theorem jet_bounds (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ i ≤ n, ∀ t, ‖iteratedFDeriv ℝ i profile t‖ ≤ C) ∧
      ∀ i < n, ∀ x : Vec, x ≠ 0 →
        ‖iteratedFDeriv ℝ (i+1) (fun y : Vec => ‖y‖) x‖ * ‖x‖^i ≤ C := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,?_,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    intro i hi t
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero, Real.norm_of_nonneg (profile_mem t).1]
    exact (profile_mem t).2
  | succ n ih =>
    obtain ⟨C,hC,hp,hr⟩ := ih
    obtain ⟨U,_,hu⟩ := profile_derivatives n
    obtain ⟨V,_,hv⟩ := radial_bound n
    refine ⟨max C (max U V),hC.trans (le_max_left _ _),?_,?_⟩
    · intro i hi t
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact (hu t).trans ((le_max_left U V).trans (le_max_right _ _))
      exact (hp i (Nat.le_of_lt_succ hi) t).trans (le_max_left _ _)
    · intro i hi x hx
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
      · exact (hv x hx).trans ((le_max_right U V).trans (le_max_right _ _))
      exact (hr i hi x hx).trans (le_max_left _ _)

def jetCost (n : ℕ) := (jet_bounds n).choose

theorem jetCost_ge (n : ℕ) : 1 ≤ jetCost n := (jet_bounds n).choose_spec.1

def cost (n : ℕ) := (n.factorial : ℝ) * jetCost n * jetCost n ^ n

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by
  have h := jetCost_ge n
  unfold cost
  positivity

theorem argument_bound (hb : 0 < b) {x : Vec} (hx : b ≤ ‖x‖)
    {i n : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (a : ℝ) :
    ‖iteratedFDeriv ℝ i (fun y : Vec => (‖y‖-a)/b) x‖ ≤ (jetCost n / b)^i := by
  cases i with
  | zero => omega
  | succ i =>
    have hx' := norm_pos_iff.mp (hb.trans_le hx)
    have hb' : ‖iteratedFDeriv ℝ (i+1) (fun y : Vec => ‖y‖) x‖ * b^i ≤ jetCost n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hx _) (norm_nonneg _)).trans
        ((jet_bounds n).choose_spec.2.2 i hn x hx')
    rw [affine_norm_jet _ _ _ hx',norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb).le,div_pow,
      le_div_iff₀ (by positivity)]
    refine le_trans ?_ (le_self_pow₀ (jetCost_ge n) (Nat.succ_ne_zero i))
    rw [pow_succ]
    convert hb' using 1
    field_simp


theorem shell_bound (hb : 0 < b) (hba : b ≤ a) (x : Vec) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shell a b) x‖ ≤ cost n / b^n := by
  rcases lt_or_ge ‖x‖ a with hx | hx
  · cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero, shell_one hb hx.le, norm_one,pow_zero,div_one,cost,
        Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,mul_one]
      exact jetCost_ge _
    | succ n =>
      rw [((shell_germ hb hx).iteratedFDeriv (𝕜 := ℝ) (n+1)).eq_of_nhds, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),
        Pi.zero_apply,norm_zero]
      exact div_nonneg (cost_nonneg _) (by positivity)
  let S : Set Vec := {0}ᶜ
  let f := fun y : Vec => (‖y‖-a)/b
  have hs : IsOpen S := isOpen_compl_singleton
  have hx' : x ∈ S := norm_pos_iff.mp ((hb.trans_le hba).trans_le hx)
  have hf : ContDiffOn ℝ ∞ f S := fun y hy =>
    (((contDiffAt_norm ℝ (show y ≠ 0 from hy)).sub contDiffAt_const).div_const b).contDiffWithinAt
  have hg (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i profile univ (f x)‖ ≤ jetCost n := by
    rw [iteratedFDerivWithin_univ]
    exact (jet_bounds n).choose_spec.2.1 i hi _
  have hd (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f S x‖ ≤ (jetCost n / b)^i := by
    rw [iteratedFDerivWithin_of_isOpen i hs hx']
    exact argument_bound hb (hba.trans hx) hi hn a
  have h := norm_iteratedFDerivWithin_comp_le profile_smooth.contDiffOn hf
    (by simp : (n : ℕ∞ω) ≤ ∞) uniqueDiffOn_univ hs.uniqueDiffOn (mapsTo_univ _ _) hx' hg hd
  rw [iteratedFDerivWithin_of_isOpen n hs hx',div_pow, ← mul_div_assoc] at h
  exact h


end Hexagon.Radial
