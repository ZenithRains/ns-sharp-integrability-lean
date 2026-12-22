module

public import CriticalNS.Iteration.TraceExtend
public import CriticalNS.Iteration.GridSourceFixed
public import CriticalNS.Iteration.StepInput
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 将修正场的局域原像从选取区间延拓至全实轴。轨道格点的两端已在能量的时间支撑以外，门函数使修正原像为零。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c D q t α β σ T : ℝ}
    {W Y Z H : Velocity} {R' : ℝ → ℝ} {ψ : ℝ → Torus → ℝ}

theorem energyTime_inside (hb : 0 < b) (ha : 0 < a)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1) (ht : energyTime E b a t ≠ 0) :
    |t| < gridEnd b (T/spacing b a) := by
  rw [energyTime_eq E hb ha,energyAt] at ht
  have hn : E (spacing b a * (t / τ b)) ≠ 0 := fun h => by rw [h,zero_div] at ht; contradiction
  have hp := spacing_pos hb ha
  have hτ := τ_pos hb
  have hu := hT _ hn
  rw [abs_mul,abs_of_pos hp] at hu
  have hh : |t / τ b| ≤ T/spacing b a :=
    (le_div_iff₀ hp).mpr (by linarith)
  rw [abs_div,abs_of_pos hτ] at hh
  unfold gridEnd
  exact (div_lt_iff₀' hτ).mp (by linarith : |t| / τ b < T/spacing b a + 4)

theorem energyTime_external (hb : 0 < b) (ha : 0 < a)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (ht : t ∉ Ioo α β) : energyTime E b a t = 0 := by
  by_contra h
  obtain ⟨hl,hr⟩ := abs_lt.mp (energyTime_inside hb ha hT h)
  exact ht ⟨lt_of_le_of_lt (hwin (left_mem_Icc.mpr (hl.trans hr).le)).1 hl,
    lt_of_lt_of_le hr (hwin (right_mem_Icc.mpr (hl.trans hr).le)).2⟩

theorem equivariant_null : Equivariant 0 := by
  intro g x
  simp

variable (m : MovingCut α β σ (relativeRadius D (extendedRadius E c b a q)) R'
    (layerGate n D 13 17 (extendedRadius E c b a q) (gateTime E b a q)) ψ)
include m

theorem localInput_quiet (hq : 0 < q)
    (hR : 0 < extendedRadius E c b a q t) (hr : extendedRadius E c b a q t ≤ D/40)
    (Z : Velocity) (ht : energyTime E b a t ≤ 2*q) :
    m.localInput Z t = 0 := by
  rw [m.localInput_layer Z hR hr,(gateTime_off hq ht).1,zero_smul]

theorem localInput_layer_outside (ha : 0 < a) (hq : 0 < q)
    (hR : 0 < extendedRadius E c b a q t) (hr : extendedRadius E c b a q t ≤ D/40)
    (Z : Velocity) (x : Torus) (hx : layer n (shellRadius E c b a t) 17 / D < flatDist x 0) :
    m.localInput Z t x = 0 := by
  rcases le_or_gt (energyTime E b a t) (2*q) with ht|ht
  · rw [localInput_quiet m hq hR hr Z ht]
    rfl
  have hd : 0 < D := by linarith
  rw [← extendedRadius_eq ha (by linarith : q ≤ energyTime E b a t) c] at hx
  rw [m.localInput_layer Z hR hr,Pi.smul_apply,
    unitLocal_outside (m.pos t)
      (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
      (layer_small n hR hr (by norm_num) (by norm_num))
      (layerCut_outside n hR hd (by norm_num)) _ x hx,smul_zero]

theorem localInput_equivariant (ht : t ∈ Icc α β) (hz : Equivariant (Z t)) :
    Equivariant (m.localInput Z t) :=
  unitLocal_equivariant (m.pos t) (m.smooth t ht)
    (fun g x => by simp only [layerGate,layerCut,cutoff_act]) hz


theorem localInput_global (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (hR : ∀ t, 0 < extendedRadius E c b a q t) (hr : ∀ t, extendedRadius E c b a q t ≤ D/40)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hab : α ≤ β) (h : TimeTrace Z H α β) :
    GlobalTrace (m.localInput Z) (extendZero α β (m.slope Z H)) := by
  have hzero : ∀ t, t ∉ Ioo α β → m.localInput Z t = 0 := by
    intro t ht
    exact localInput_quiet m hq (hR t) (hr t) Z
      ((energyTime_external hb ha hT hwin ht).trans_le (by positivity))
  have he : extendZero α β (m.localInput Z) = m.localInput Z := by
    funext t
    by_cases ht : t ∈ Icc α β
    · exact extendZero_on ht _
    exact (extendZero_off ht _).trans (hzero t (fun h => ht (Ioo_subset_Icc_self h))).symm
  have h' := (h.localize m).extend hab (hzero α (by simp)) (hzero β (by simp))
  rwa [he] at h'

omit m in
structure LayerTrace (n : ℕ) (E : ℝ → ℝ) (c b a D k q : ℝ) (W Y : Velocity) : Prop where
  trace : GlobalTrace W Y
  localAt : ∀ t, (energyTime E b a t ≤ q → W t = 0) ∧ Equivariant (W t) ∧
    ∀ x, layer n (shellRadius E c b a t) k / D < flatDist x 0 → W t x = 0

theorem localInput_trace (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (hR : ∀ t, 0 < extendedRadius E c b a q t) (hr : ∀ t, extendedRadius E c b a q t ≤ D/40)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hab : α ≤ β) (h : TimeTrace Z H α β) (hz : ∀ t ∈ Icc α β, Equivariant (Z t)) :
    LayerTrace n E c b a D 17 (2*q) (m.localInput Z) (extendZero α β (m.slope Z H)) := by
  refine ⟨localInput_global m hb ha hq hR hr hT hwin hab h, fun t => ?_⟩
  have ht := localInput_quiet m hq (hR t) (hr t) Z
  refine ⟨ht,?_,localInput_layer_outside m ha hq (hR t) (hr t) Z⟩
  by_cases hm : t ∈ Icc α β
  · exact localInput_equivariant m hm (hz t hm)
  rw [ht ((energyTime_external hb ha hT hwin
    (fun hv => hm (Ioo_subset_Icc_self hv))).trans_le (by positivity))]
  exact equivariant_null


end CriticalNS.Scheme
