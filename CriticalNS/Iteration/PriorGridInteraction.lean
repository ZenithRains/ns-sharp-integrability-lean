module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.PriorGridScale
public import CriticalNS.Iteration.PriorPulseSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 旧小核同时用于局部能量和混合应力。各核位置仅通过与新轨道的分离条件出现。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {N n : ℕ} {d Q F H R : ℝ} {κ : Type} {I : Finset κ}
    {level : κ → Fin n} {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec}
    {Y : κ → Torus} {u y : Slice}

/-- 一个给定时刻的旧小核。保留每个核来源层的实际对数，位置在使用时给出。 -/
structure PriorSmallAt (d Q : ℝ) (N n : ℕ) (I : Finset κ) (level : κ → Fin n)
    (r A : κ → ℝ) (K : κ → Hill.Kernel) (ξ : κ → Vec) : Prop where
  count : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48
  radius : ∀ j ∈ I, 0 < r j ∧ pace.L d γ₁ N n*r j ≤ 1/100 ∧ r j ≤ pace.B N n^(-(9/20:ℝ))
  kernel : ∀ j ∈ I, (K j).rOut ≤ 1
  direction : ∀ j ∈ I, ‖ξ j‖ = 1
  amplitude : ∀ j ∈ I, |A j| * r j ≤ priorPulseFactor Q * (pace.B N (level j)/pace.B N n) * √(pace.B N n)
  log : ∀ j ∈ I, profileLog (pace.L d γ₁ N n * r j) ≤
    gridProfileLog (pace.L d γ₁ N (level j)) (pace.B N (level j)) Q

theorem PriorSmallAt.of_rescaled {pace : Pace} {s a : κ → ℝ} (hd : 0 < d)
    (hc : ∀ i : Fin n, (I.filter (fun j => level j = i)).card ≤ 48)
    (hs : ∀ j ∈ I, 0 < s j ∧ pace.L d γ₁ N (level j)*s j ≤ 1/100)
    (hr : ∀ j ∈ I, gridRadiusLower Q ≤ pace.B N (level j)*s j)
    (he : ∀ j ∈ I, a j^2*s j^3 ≤ gridEnergy Q)
    (hk : ∀ j ∈ I, (K j).rOut ≤ 1) (hξ : ∀ j ∈ I, ‖ξ j‖ = 1)
    (ht : ∀ j ∈ I, pace.L d γ₁ N (level j)/pace.L d γ₁ N n*s j ≤ pace.B N n^(-(9/20:ℝ))) :
    PriorSmallAt pace d Q N n I level (fun j => pace.L d γ₁ N (level j)/pace.L d γ₁ N n*s j)
      (fun j => U (pace.B N (level j)) (pace.L d γ₁ N (level j)) /
        U (pace.B N n) (pace.L d γ₁ N n) * a j) K ξ := by
  have hl := pace.L_pos hd γ₁ N n
  refine ⟨hc,?_,hk,hξ,?_,?_⟩
  · intro j hj
    exact ⟨mul_pos (div_pos (pace.L_pos hd γ₁ N _) hl) (hs j hj).1,
      by rw [prior_radius_unit hl]; exact (hs j hj).2,ht j hj⟩
  · exact fun j hj => prior_amplitude_bound hl (pace.L_pos hd γ₁ N _) (pace.B_pos N _) (pace.B_pos N _)
      (hs j hj).1 (hr j hj) (he j hj)
  · exact fun j hj => prior_profileLog_bound hl (pace.L_pos hd γ₁ N _) (hs j hj).1
      (hr j hj) (hs j hj).2

theorem PriorSmallAt.smooth {pace : Pace} (h : PriorSmallAt pace d Q N n I level r A K ξ) (hd : 0 < d)
    (Y : κ → Torus) :
    SmoothSlice (∑ j ∈ I, A j • profile (pace.L d γ₁ N n) (r j) (K j) (ξ j) (Y j)) :=
  smoothSlice_sum I (smooth_wave_family (pace.L_pos hd γ₁ N n)
    (fun j hj => (h.radius j hj).1) (fun j hj => (h.radius j hj).2.1) h.kernel ξ Y)

theorem PriorSmallAt.solenoidal {pace : Pace} (h : PriorSmallAt pace d Q N n I level r A K ξ) (hd : 0 < d)
    (Y : κ → Torus) :
    divergenceX (∑ j ∈ I, A j • profile (pace.L d γ₁ N n) (r j) (K j) (ξ j) (Y j)) = 0 :=
  waves_solenoidal (pace.L_pos hd γ₁ N n) (fun j hj => (h.radius j hj).1)
    (fun j hj => (h.radius j hj).2.1) h.kernel ξ Y A

theorem PriorSmallAt.mass {pace : Pace} (h : PriorSmallAt pace d Q N n I level r A K ξ) (hd : 0 < d)
    (hN : 2 ≤ N) (Y : κ → Torus) :
    let l := pace.L d γ₁ N n
    let b := pace.B N n
    let Z := 48 * priorPulseFactor Q
    let J := gridProfileLogBase d γ₁ Q * m N n ^ 4
    let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
    (∫ x, ‖v x‖ ∂boxVolume l) ≤ 4*π * velocityCost * (Z*J) * b^(-(2/5:ℝ)) ∧
    (∫ x, ‖spatialGradient l⁻¹ v x‖ ∂boxVolume l) ≤ profileSlopeCost * Z * b^((1/20:ℝ)) :=
  small_sum_uniform (pace.L_pos hd γ₁ N n) (pace.B_pos N n) (fun j hj => (h.radius j hj).1)
    (fun j hj => (h.radius j hj).2.1) h.kernel h.direction (fun j hj => (h.radius j hj).2.2)
    h.amplitude (prior_grid_weight (pace := pace) h.count Q N)
    (mul_nonneg (gridProfileLogBase_pos d Q γ₁_pos.le).le (pow_nonneg (m_nonneg _ _) _))
    (fun j hj => (h.log j hj).trans (prior_gridProfileLog (pace := pace) hN hd (level j).isLt.le Q)) Y

def priorCoreCost (Q : ℝ) := 2^3 * valueTailCost greenCost * (48 * priorPulseFactor Q)

theorem priorCoreCost_pos (Q : ℝ) : 0 < priorCoreCost Q := by
  have hv := value_cost_pos
  have ho := priorPulseFactor_pos Q
  unfold priorCoreCost
  positivity

theorem PriorSmallAt.on_core {pace : Pace} {x t : Torus} (h : PriorSmallAt pace d Q N n I level r A K ξ)
    (hd : 0 < d) (hsep : ∀ j ∈ I, pace.L d γ₁ N n * separation (pace.B N n) ≤ flatDist x (Y j))
    (ht : flatDist t x ≤ pace.L d γ₁ N n * separation (pace.B N n)/2) :
    ‖(∑ j ∈ I, A j • profile (pace.L d γ₁ N n) (r j) (K j) (ξ j) (Y j)) t‖ ≤
      priorCoreCost Q * pace.B N n^(-(1/10:ℝ)) := by
  have hv := value_cost_pos
  exact (prior_family_on_core (pace.L_pos hd γ₁ N n) (pace.B_pos N n) h.radius h.kernel
    h.direction h.amplitude hsep ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (prior_grid_weight (pace := pace) h.count Q N) (by positivity))
      (Real.rpow_pos_of_pos (pace.B_pos N n) _).le)

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {w : ι → ℝ} {M t : ℝ} {e G : ℝ → ℝ} {X : GridIndex J → ℝ → Vec}

theorem PriorSmallAt.open_core {pace : Pace} (h : PriorSmallAt pace d Q N n I level r A K ξ) (hd : 0 < d)
    (hsep : ∀ p ∈ copies (openOrbits (pace.B N n) z t), ∀ j ∈ I,
      pace.L d γ₁ N n * separation (pace.B N n) ≤ flatDist (gridCopyPos (pace.L d γ₁ N n) X t p) (Y j))
    (hu : ∀ x, ‖u x‖ ≤ F * pace.B N n^((19/20:ℝ))) (hy : ∀ x, ‖y x‖ ≤ R) :
    let l := pace.L d γ₁ N n
    let b := pace.B N n
    let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
    ∀ i ∈ openOrbits b z t, ∀ x, flatDist x (scaledWrap l (X i t)) ≤ l * separation b/2 →
      ‖(u+v+y) x‖ ≤ F * b^((19/20:ℝ)) + priorCoreCost Q * b^(-(1/10:ℝ)) + R := by
  intro l b v i hi x hx
  have hs := hsep (i,1) (copies_mem.mpr hi)
  simp only [gridCopyPos,act_one] at hs
  simp only [Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hu x) (h.on_core hd hs hx))) (hy x))

theorem eventual_gridMixStress (hd : 0 < d) (Q : ℝ) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {κ ι : Type} {I : Finset κ} {level : κ → Fin n}
      {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus}
      {u y : Slice} {J : Finset ℤ} {z : ↥J → OptionSpace ι} {w : ι → ℝ} {M t : ℝ}
      {e G : ℝ → ℝ} {k : Hill.Kernel} {X : GridIndex J → ℝ → Vec},
      let l := pace.L d γ₁ N n
      let b := pace.B N n
      let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
      PriorSmallAt pace d Q N n I level r A K ξ →
      (∀ i, 0 < w i) → 0 < M → (∀ s, G s ≤ 10) → k.rOut ≤ 1 →
      (∀ i ∈ activeOrbits Q w b M e G z t, l*gridRadius Q w b z i ≤ 1/100) →
      GridSeparated l b z X t →
      (∀ p ∈ copies (openOrbits b z t), ∀ j ∈ I,
        l * separation b ≤ flatDist (gridCopyPos l X t p) (Y j)) →
      SmoothSlice u → divergenceX u = 0 →
      (∀ x, ‖u x‖ ≤ F * b^((19/20:ℝ))) →
      (∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ H * b^((7/5:ℝ))) →
      SmoothSlice y → (∀ x, ‖y x‖ ≤ 1) → (∀ x, ‖spatialGradient l⁻¹ y x‖ ≤ 1) →
      StressPrice l⁻¹ (gridMixStress l Q w b M e G z k X t u v y) (η b γ₂) 1 := by
  have hZ : 0 ≤ 48 * priorPulseFactor Q := mul_nonneg (by norm_num) (priorPulseFactor_pos Q).le
  filter_upwards [eventually_ge_atTop 2, eventual_grid_mix (pace := pace) hd Q hZ hF hH] with N hN hm
  intro n κ ι I level A r K ξ Y u y J z w M t e G k X l b v
    h hw hM hG hk hr hsep hxy hu hu₀ h₀ h₁ hy hy₀ hy₁
  let S (j : κ) := priorPulseFactor Q * (pace.B N (level j)/pace.B N n)
  let J' (j : κ) := gridProfileLog (pace.L d γ₁ N (level j)) (pace.B N (level j)) Q
  have hp (j : κ) : 0 ≤ J' j := zero_le_one.trans (gridProfileLog_ge _ _ _)
  have hs (j : κ) : 0 ≤ S j := mul_nonneg (priorPulseFactor_pos Q).le
    (div_pos (pace.B_pos N _) (pace.B_pos N _)).le
  obtain ⟨hf,ht⟩ := hm n I S J' (fun j _ => hs j) (prior_grid_weight (pace := pace) h.count Q N)
    (fun j _ => ⟨hp j,prior_gridProfileLog (pace := pace) hN hd (level j).isLt.le Q⟩)
  have htensor := gridMixStress_actual (pace.L_pos hd γ₁ N n) (pace.B_ge_one N n) hw hM hG hk hr hsep
    h.radius h.kernel h.direction h.amplitude
    (fun j hj => ⟨hp j,h.log j hj⟩)
    (fun p hp => hxy p (copies_mem.mpr (activeOrbits_subset (copies_mem.mp hp))))
    hu hu₀ h₀ h₁ hy hy₀ hy₁
  exact ⟨htensor.smooth,htensor.mass.trans ht,htensor.div.trans hf⟩

end CriticalNS.Scheme
