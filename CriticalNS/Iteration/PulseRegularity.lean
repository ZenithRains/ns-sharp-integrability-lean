module

public import CriticalNS.Iteration.PulseExtension
public import CriticalNS.Iteration.DampedMovingBand
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 移动输入的空间正则性及其时间差商。只在闭窗口上约束中心与速度，
振幅在窗口两端和外部为零。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Chart CriticalNS.Fourier Rotations Hill Damped MeasureTheory
open scoped NNReal
variable {l r a b s t : ℝ} {u : Slice} {X : ℝ → Vec} {A : ℝ → ℝ}
    {K : Hill.Kernel} {V : Velocity} {ξ : Vec} {C L N M G : ℝ≥0}

theorem shifted_diff (hu : SmoothSlice u) (hl : 0 < l)
    (hg : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G)
    (hX : LipschitzOnWith L X (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : Torus) :
    ‖shifted u (scaledWrap l (X s)) x - shifted u (scaledWrap l (X t)) x‖ ≤
      G * (L * dist s t) := by
  have hf := flatDist_scaledWrap_le hl (X t) (X s)
  rw [dist_comm (X t)] at hf
  have hx := hf.trans (mul_le_mul_of_nonneg_left (hX.dist_le_mul s hs t ht) hl.le)
  refine (gradient_lipschitz (inv_pos.mpr hl) hu hg _ _).trans ?_
  rw [show flatDist (x - scaledWrap l (X t)) (x - scaledWrap l (X s)) =
    flatDist (scaledWrap l (X t)) (scaledWrap l (X s)) by
      simp only [flatDist, Pi.sub_apply, dist_sub_left]]
  exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ l⁻¹*G)).trans_eq (by field_simp)

theorem moving_lip (hu : SmoothSlice u) (hl : 0 < l)
    (hm : ∀ x, ‖u x‖ ≤ M) (hg : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G)
    (hX : LipschitzOnWith L X (Icc a b)) (hA : LipschitzWith C A)
    (hn : ∀ t ∈ Icc a b, |A t| ≤ N) (x : Torus) :
    LipschitzOnWith (C*M + N*G*L) (fun t => A t • shifted u (scaledWrap l (X t)) x) (Icc a b) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht => ?_
  let f (v : ℝ) := shifted u (scaledWrap l (X v)) x
  have he : A s • f s - A t • f t = (A s - A t) • f s + A t • (f s-f t) := by
    rw [sub_smul,smul_sub,sub_add_sub_cancel]
  change dist (A s • f s) (A t • f t) ≤ _
  rw [dist_eq_norm_sub, he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,← dist_eq_norm_sub, Real.norm_eq_abs]
  have hm' : ‖f s‖ ≤ M := hm _
  exact (add_le_add (mul_le_mul (hA.dist_le_mul _ _) hm' (norm_nonneg _) (by positivity))
    (mul_le_mul (hn _ ht) (shifted_diff hu hl hg hX hs ht x) (norm_nonneg _)
      N.coe_nonneg)).trans_eq (by push_cast; ring)

theorem smooth_movingInput (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (A : ℝ → ℝ) (X : ℝ → Vec) (t : ℝ) : SmoothSlice (movingInput l r K ξ A X t) :=
  (inputProfile_smooth hl hr hk ξ _).smul _

theorem movingInput_partials (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (A : ℝ → ℝ) (X : ℝ → Vec) (t : ℝ) (j : List Axis) :
    partialsSlice j (movingInput l r K ξ A X t) =
      A t • shifted (partialsSlice j (periodInput (l*r) K ξ)) (scaledWrap l (X t)) := by
  rw [movingInput,partialsSlice_smul (inputProfile_smooth hl hr hk ξ _),← shifted_partials]
  rfl

theorem smooth_top {F : Type*} [NormedAddCommGroup F] {g : Torus → F} (hg : Continuous g) :
    ∃ M : ℝ≥0, ∀ x, ‖g x‖ ≤ M := by
  obtain ⟨T,hT⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨T.toNNReal,fun x => (hT x (mem_univ _)).trans (Real.le_coe_toNNReal _)⟩

theorem movingInput_global (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2) (ξ : Vec)
    (hab : a ≤ b) (hX : LipschitzOnWith L X (Icc a b)) (hA : LipschitzWith C A)
    (hz : ∀ t, t ≤ a ∨ b ≤ t → A t = 0) (j : List Axis) :
    ∃ H, ∀ x, LipschitzWith H (fun t => partialsSlice j (movingInput l r K ξ A X t) x) := by
  have hu := smooth_partialsSlice (smooth_periodInput (mul_pos hl hr) hk ξ) j
  obtain ⟨M,hM⟩ := smooth_top hu.continuous
  obtain ⟨G,hG⟩ := smooth_top (continuous_spatialGradient l⁻¹ hu)
  obtain ⟨N,hN⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  refine ⟨C*M+N.toNNReal*G*L,fun x => ?_⟩
  simp only [movingInput_partials hl hr hk,Pi.smul_apply]
  refine pulse_extension hab (moving_lip hu hl hM hG hX hA ?_ x) ?_
  · exact fun t ht => (Real.norm_eq_abs _).symm.le.trans
      ((hN t ht).trans (Real.le_coe_toNNReal _))
  · intro t ht
    rw [hz t ht,zero_smul]


def movingRate (l r : ℝ) (K : Hill.Kernel) (ξ : Vec)
    (A : ℝ → ℝ) (X : ℝ → Vec) (V : Velocity) (s : ℝ) :=
  inputSlope l r K ξ (scaledWrap l (X s)) (A s) (deriv A s) (V s)

theorem movingInput_zero (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (X : ℝ → Vec)
    (h : A t = 0) : movingInput l r K ξ A X t = 0 := by
  rw [movingInput,h,zero_smul]

theorem movingRate_zero (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (X : ℝ → Vec) (V : Velocity) (h : A t = 0) (hd : deriv A t = 0) :
    movingRate l r K ξ A X V t = 0 := by
  rw [movingRate,inputSlope,hd,zero_smul,h,along_smul_input (inputProfile_smooth hl hr hk ξ _),
    zero_smul,smul_zero,sub_zero]

theorem movingInput_ae (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hX : CenterMotion l (Icc a b) V A ξ X) (hA : LipschitzWith C A)
    (hz : ∀ t, t ≤ a ∨ b ≤ t → A t = 0) :
    ∀ᵐ t, ∀ x, HasDerivAt (fun s => movingInput l r K ξ A X s x)
      (movingRate l r K ξ A X V t x) t := by
  filter_upwards [hA.ae_differentiableAt_real,Measure.ae_ne volume a,Measure.ae_ne volume b]
    with t ht h₁ h₂
  by_cases hi : t ∈ Ioo a b
  · exact movingInput_derivative hl hr hk hX hi ht.hasDerivAt
  have ha : A =ᶠ[𝓝 t] fun _ => 0 := by
    rcases lt_or_gt_of_ne h₁ with h|h
    · filter_upwards [gt_mem_nhds h] with s hs
      exact hz s (.inl (le_of_lt hs))
    have hb : b < t := lt_of_le_of_ne (le_of_not_gt fun h' => hi ⟨h,h'⟩) h₂.symm
    filter_upwards [lt_mem_nhds hb] with s hs
    exact hz s (.inr (le_of_lt hs))
  have hd : deriv A t = 0 := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ha |>.deriv
  rw [movingRate_zero hl hr hk ξ X V ha.self_of_nhds hd]
  intro x
  refine (hasDerivAt_const t (0:Vec)).congr_of_eventuallyEq ?_
  exact ha.mono fun s hs => congrFun (movingInput_zero l r K ξ X hs) x

theorem movingInput_trace (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hab : a ≤ b) (hX : CenterMotion l (Icc a b) V A ξ X)
    (hL : LipschitzOnWith L X (Icc a b)) (hA : LipschitzWith C A)
    (hz : ∀ t, t ≤ a ∨ b ≤ t → A t = 0) (s t : ℝ) :
    TimeTrace (movingInput l r K ξ A X) (movingRate l r K ξ A X V) s t := by
  choose H hH using movingInput_global hl hr hk ξ hab hL hA hz
  refine ⟨fun y _ => smooth_movingInput hl hr hk ξ A X y,
    ae_of_all _ fun _ => smooth_inputSlope hl hr hk ξ _ _ _ _, ?_,
    ae_restrict_of_ae (movingInput_ae hl hr hk hX hA hz)⟩
  intro k
  exact ⟨(words k).sup H,fun j hj x =>
    ((hH j x).weaken (Finset.le_sup (f := H) (mem_words.mpr hj))).lipschitzOnWith⟩


end CriticalNS.Pulse
