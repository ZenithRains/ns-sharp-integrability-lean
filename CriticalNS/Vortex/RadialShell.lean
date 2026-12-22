module

public import CriticalNS.Vortex.RadialJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 固定剖面的径向截断。在半径 a、宽度 b 的过渡带上逐阶提取 s⁻ᵏ，
其中 0 < s ≤ min a b。窄过渡带可直接取 s = b。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Radial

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

theorem argument_bound_scaled {s : ℝ} (hs : 0 < s) (hsb : s ≤ b) {x : Vec} (hx : s ≤ ‖x‖)
    {i n : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (a : ℝ) :
    ‖iteratedFDeriv ℝ i (fun y : Vec => (‖y‖-a)/b) x‖ ≤ (s/b) * (jetCost n / s)^i := by
  cases i with
  | zero => omega
  | succ i =>
    have hb := hs.trans_le hsb
    have hx' := norm_pos_iff.mp (hs.trans_le hx)
    have hb' : ‖iteratedFDeriv ℝ (i+1) (fun y : Vec => ‖y‖) x‖ * s^i ≤ jetCost n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hx _) (norm_nonneg _)).trans
        ((jet_bounds n).choose_spec.2.2 i hn x hx')
    rw [affine_norm_jet _ _ _ hx',norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb).le,
      show b⁻¹ = s / b * s⁻¹ by field_simp,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos hs hb).le
    rw [div_pow,le_div_iff₀ (by positivity)]
    refine le_trans ?_ (le_self_pow₀ (jetCost_ge n) (Nat.succ_ne_zero i))
    rw [pow_succ]
    convert hb' using 1
    field_simp


theorem argument_bound_of_le {s : ℝ} (hs : 0 < s) (hsb : s ≤ b) {x : Vec} (hx : s ≤ ‖x‖)
    {i n : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (a : ℝ) :
    ‖iteratedFDeriv ℝ i (fun y : Vec => (‖y‖-a)/b) x‖ ≤ (jetCost n / s)^i := by
  have h := jetCost_ge n
  exact (argument_bound_scaled hs hsb hx hi hn a).trans
    (mul_le_of_le_one_left (by positivity) ((div_le_one (hs.trans_le hsb)).mpr hsb))

theorem argument_bound (hb : 0 < b) {x : Vec} (hx : b ≤ ‖x‖)
    {i n : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (a : ℝ) :
    ‖iteratedFDeriv ℝ i (fun y : Vec => (‖y‖-a)/b) x‖ ≤ (jetCost n / b)^i :=
  argument_bound_of_le hb le_rfl hx hi hn a

/-- t^n = s/b 使每个低阶内函数导数至少保留一个 s/b。 -/
theorem shell_bound_scaled {s : ℝ} (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (x : Vec) {n : ℕ} (hn₀ : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (shell a b) x‖ ≤ (s/b) * (cost n / s^n) := by
  have hb := hs₀.trans_le hsb
  rcases lt_or_ge ‖x‖ a with hx | hx
  · rw [((shell_germ hb hx).iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds,
      iteratedFDeriv_const_of_ne hn₀,Pi.zero_apply,norm_zero]
    exact mul_nonneg (div_pos hs₀ hb).le (div_nonneg (cost_nonneg _) (by positivity))
  have hq : s/b ∈ Icc ((0:ℝ)^n) (1^n) := by
    rw [zero_pow hn₀,one_pow]
    exact ⟨(div_pos hs₀ hb).le,(div_le_one hb).mpr hsb⟩
  obtain ⟨t,ht,hp⟩ := intermediate_value_Icc zero_le_one
    ((continuous_id'.pow n).continuousOn (s := Icc (0:ℝ) 1)) hq
  change t^n = s/b at hp
  let S : Set Vec := {0}ᶜ
  let f := fun y : Vec => (‖y‖-a)/b
  have hs : IsOpen S := isOpen_compl_singleton
  have hx' : x ∈ S := norm_pos_iff.mp ((hs₀.trans_le hsa).trans_le hx)
  have hf : ContDiffOn ℝ ∞ f S := fun y hy =>
    (((contDiffAt_norm ℝ (show y ≠ 0 from hy)).sub contDiffAt_const).div_const b).contDiffWithinAt
  have hg (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i profile univ (f x)‖ ≤ jetCost n := by
    rw [iteratedFDerivWithin_univ]
    exact (jet_bounds n).choose_spec.2.1 i hi _
  have hd (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f S x‖ ≤ (t*(jetCost n / s))^i := by
    rw [iteratedFDerivWithin_of_isOpen i hs hx']
    rw [mul_pow]
    have h := jetCost_ge n
    refine (argument_bound_scaled hs₀ hsb (hsa.trans hx) hi hn a).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← hp]
    exact pow_le_pow_of_le_one ht.1 ht.2 hn
  have h := norm_iteratedFDerivWithin_comp_le profile_smooth.contDiffOn hf
    (by simp : (n : ℕ∞ω) ≤ ∞) uniqueDiffOn_univ hs.uniqueDiffOn (mapsTo_univ _ _) hx' hg hd
  rw [iteratedFDerivWithin_of_isOpen n hs hx',mul_pow,hp,div_pow] at h
  refine h.trans_eq ?_
  unfold cost
  ring

theorem shell_bound_of_le {s : ℝ} (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (x : Vec) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shell a b) x‖ ≤ cost n / s^n := by
  by_cases hn : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (shell_mem a b x).1,
      pow_zero,div_one,cost,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,mul_one]
    exact (shell_mem a b x).2.trans (jetCost_ge _)
  exact (shell_bound_scaled hs₀ hsa hsb x hn).trans
    (mul_le_of_le_one_left (div_nonneg (cost_nonneg _) (by positivity))
      ((div_le_one (hs₀.trans_le hsb)).mpr hsb))

theorem shell_bound (hb : 0 < b) (hba : b ≤ a) (x : Vec) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shell a b) x‖ ≤ cost n / b^n :=
  shell_bound_of_le hb hba le_rfl x n
end CriticalNS.Radial
