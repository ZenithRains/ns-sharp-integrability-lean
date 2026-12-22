module

public import CriticalNS.Iteration.GridEnergyBudget
public import CriticalNS.Iteration.LocalGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 选中的真实网格在恢复单位后的单步能量间隙。时间修正仅输入所需的速度、配对及低能消失性质。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill
open scoped Real RealInnerProductSpace Topology

variable {b l a D s Q T C F H R : ℝ} {v : Velocity} {u y : Slice} {K : Hill.Kernel}
    {k : ℕ} {d : Fin (k+1) → ℝ} {E : ℝ → ℝ}

theorem gridPhysicalEnergy_zero (hl : 0 < l) (hu : SmoothSlice u)
    (he : physicalEnergy l⁻¹ u = 0) : u = 0 := by
  rw [physicalEnergy,inv_inv,integral_boxVolume hl] at he
  have hi := (mul_eq_zero.mp he).resolve_left (by positivity)
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (μ := dx) (.of_compactSpace _))).mp hi
  have hz : u =ᵐ[dx] (0 : Slice) := by
    filter_upwards [ha] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  exact Measure.eq_of_ae_eq hz hu.continuous continuous_const

theorem gridPhysicalEnergy_old (hb : 0 < b) (hl : 0 < l)
    (hv : u = rescaledVelocity b l v (τ b*s)) :
    energy v (spacing b (b*l)*s) / (b*l) = physicalEnergy l⁻¹ u := by
  rw [hv,← one_div l,rescaledVelocity_energy hb hl,← time_spacing hb hl,
    ← mul_assoc,mul_comm (timeUnit b l) (τ b)]
  rfl

theorem gridSolenoidal_add (hu : SmoothSlice u) (hy : SmoothSlice y)
    (hu₀ : divergenceX u = 0) (hy₀ : divergenceX y = 0) : divergenceX (u+y) = 0 := by
  have he : divergenceX (u+y) = fun x => divergenceX u x + divergenceX y x := by
    funext x
    unfold divergenceX
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun (partialX_add (hu i) (hy i) i) x
  funext x
  simp [he,hu₀,hy₀]

theorem gridEquivariant_add (hu : Equivariant u) (hy : Equivariant y) : Equivariant (u+y) :=
  fun g x => by simp only [Pi.add_apply,hu g x,hy g x,map_add]

theorem SupportedOptions.nominal {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    (hz : SupportedOptions (energyAt E b a) z)
    (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i) (Q : ℝ)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    (hg : gap (E (spacing b a*s)) a (energy v (spacing b a*s))) :
    (∑ i ∈ openOrbits b z (τ b*s), Pulse.nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b (η b γ₁) (energyAt E b a) (gapAt E v b a) z i (τ b*s))) =
      Energy.target (η b γ₁) (energyAt E b a s) (gapAt E v b a s)^2 := by
  obtain ⟨μ,_,hblank,hz⟩ := hz
  exact openOrbits_nominal hb ha hd Q hT hη he hg rfl hblank hz

theorem SupportedOptions.gap_step
    {z : ↥(timeCells (T/spacing b (b*l))) → OptionSpace (Fin (k+1))}
    {X : GridIndex (timeCells (T/spacing b (b*l))) → ℝ → Vec}
    (hz : SupportedOptions (energyAt E b (b*l)) z)
    (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b) (hK : K.rOut ≤ 1/b^4)
    (hd : ∀ i, b^(-γ₂) ≤ d i)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ₂/3))
    (hgap : 4*gridRadiusUpper Q ≤ b^(9/10-γ₂/3))
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b (b*l) s - energyAt E b (b*l) t| ≤ (1/4) * |s-t|)
    (hg : ∀ r, gap (E r) (b*l) (energy v r))
    (hu : u = rescaledVelocity b l v (τ b*s))
    (hsu : SmoothSlice u) (heu : Equivariant u) (hdu : divergenceX u = 0)
    (hsy : SmoothSlice y) (hey : Equivariant y) (hdy : divergenceX y = 0)
    (hy₀ : energyAt E b (b*l) s ≤ 2*η b γ₁ → y = 0)
    (hC : 2*|energyPair l u y| + physicalEnergy l⁻¹ y ≤ C)
    (hsep : GridSeparated l b z X (τ b*s))
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hf : ∀ i ∈ openOrbits b z (τ b*s), ∀ x, flatDist x (scaledWrap l (X i (τ b*s))) ≤
      l*separation b/2 → ‖(u+y) x‖ ≤ F * b^((19/20:ℝ)) + H * b^(-(1/10:ℝ)) + R)
    (hbudget : C + 2*(gridEnergyConstant Q D F H R * b^(-(11/20:ℝ))) ≤ η b γ₁ / 10) :
    let w := gridWave l Q d b (η b γ₁) (energyAt E b (b*l)) (gapAt E v b (b*l)) z K X (τ b*s)
    gap (E (spacing b (b*l)*s)) (b*l*η b γ₁)
      (∫ x, ‖(Scale.U b l • (u+y+w)) x‖^2 ∂dx) := by
  intro w
  have hb' := zero_lt_one.trans_le hb
  have ha := mul_pos hb' hl
  have hd' : ∀ i, 0 < d i := fun i => (Real.rpow_pos_of_pos hb' _).trans_le (hd i)
  have hn := hz.nominal hb' ha hd' Q hT hη he (hg (spacing b (b*l)*s))
  have hp := η_pos hb' γ₁
  have hg₂ : 0 ≤ γ₂ := γ₂_nonneg
  have ho := gridPhysicalEnergy_old hb' hl hu
  have hw : SmoothSlice w := by
    refine gridWave_smooth hb' hl hd' ?_
    intro i hi
    have hi' := (mem_openOrbits.mp hi).1
    have h := gridRadius_small hb hl hl' hg₂ hd hs hi'
    exact (mul_le_of_le_one_right (mul_pos hl (gridRadius_pos hb' hd' Q hi')).le
      (kernel_radius_le_one hb hK)).trans_lt (h.trans_lt (by norm_num))
  have hf' := gridWave_energy_rate (e := energyAt E b (b*l)) (G := gapAt E v b (b*l))
    hb hl hl' hK hg₂ hd hs hgap hp (fun x => (gapAt_mem ha hg x).2.1) hsep
    (hsu.add hsy) (gridEquivariant_add heu hey) (gridSolenoidal_add hsu hsy hdu hdy)
    hF hH hR hf (by linarith [γ₂_pos, γ₂_lt_one_fifteenth])
  dsimp only at hf'
  rw [hn] at hf'
  refine energy_gap_physical hb' hl hp hη (hg (spacing b (b*l)*s)) ho ?_ hsu hsy hw hC hf' hbudget
  intro ht
  have hx : energyAt E b (b*l) s ≤ 2*η b γ₁ := (div_le_iff₀ ha).mpr (by linarith)
  have hmin := mul_le_of_le_one_right ha.le (show η b γ₁ ≤ 1 by linarith)
  have hu₀ := gridPhysicalEnergy_zero hl hsu (ho.symm.trans (by
    rw [(hg _).1 (ht.trans (by linarith)),zero_div]))
  have hw₀ : w = 0 := gridWave_low hb' hd' hp (show energyAt E b (b*l) s ≤ 6*η b γ₁ by linarith) hn
  rw [hw₀,hu₀,hy₀ hx,add_zero,add_zero]

end CriticalNS.Scheme
