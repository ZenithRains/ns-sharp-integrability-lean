module

public import CriticalNS.Iteration.FinitePulseEnergy
public import CriticalNS.Iteration.PulsePairing
public import CriticalNS.Iteration.PulseDefectScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
新旧脉冲与修正的交叉能量。远场约束只在投影前输入球上使用。
初步结论保留核宽、几何比例和脉冲的实际个数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale
open scoped Real

variable {l r s b d A B P Q S F G M γ C D : ℝ} {K : Hill.Kernel}
  {ξ : Vec} {u v z : Slice} {x y : Torus}

theorem core_gap_of_radius (hb : 0 < b) (hr : 0 < r) (hK : K.rOut ≤ 1)
    (hr' : r ≤ C*b^(-1+γ/3)) (hg : 4*C ≤ b^(9/10-γ/3)) :
    r*(1+K.rOut) ≤ separation b/2 := by
  have h : 4*r ≤ separation b := by
    refine (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hg (Real.rpow_pos_of_pos hb _).le).trans_eq ?_
    rw [← Real.rpow_add hb, separation]
    congr 1
    ring
  linarith [mul_le_mul_of_nonneg_left hK hr.le]

theorem small_profile_of_radius (hl : 0 < l) (hr : 0 < r) (hb : 0 < b)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hg : 100*(D*C) ≤ b^(2-γ/3)) :
    l*r ≤ 1/100 := by
  have ht : l*r ≤ D*C * b^(-2+γ/3) := by
    refine (mul_le_mul hl' hr' hr.le (hl.le.trans hl')).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg_one b,
      show D * b^(-1:ℝ) * (C * b^(-1+γ/3)) =
        D*C * (b^(-1:ℝ) * b^(-1+γ/3)) by ring,
      ← Real.rpow_add hb]
    congr 2
    ring
  have he := mul_le_mul_of_nonneg_right hg (Real.rpow_pos_of_pos hb (-2+γ/3)).le
  rw [← Real.rpow_add hb, show 2-γ/3+(-2+γ/3) = 0 by ring, Real.rpow_zero] at he
  linarith

theorem prior_on_core (hl : 0 < l) (hb : 0 < b)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hs₀ : s ≤ b^(-(9/20:ℝ))) (hB : |B| * s ≤ S * √b)
    (hsep : l * separation b ≤ flatDist x y) {t : Torus}
    (ht : flatDist t x ≤ l * separation b/2) :
    ‖(B • profile l s K ξ y) t‖ ≤
      2^3 * valueTailCost greenCost * S * b^(-(1/10:ℝ)) := by
  have hd := separation_pos hb
  have hc := value_cost_pos
  have hty := far_of_separated hl hsep ht
  have hp : (separation b/2)^3 ≤ (s+flatDist t y/l)^3 :=
    pow_le_pow_left₀ (by positivity) (hty.trans (le_add_of_nonneg_left hs.le)) 3
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (profile_tail hl hs hs' hK hξ y t) (abs_nonneg _)).trans ?_
  rw [← mul_div_assoc, mul_left_comm |B|]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hp).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prior_moments hb hs hs₀ hB).1 hc.le)
    (by positivity : 0 ≤ (separation b/2)^3)).trans_eq ?_
  rw [← (prior_core_near hb).1]
  ring

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ}

theorem prior_family_on_core {s B S : κ → ℝ} {K : κ → Hill.Kernel}
    {η : κ → Vec} {Y : κ → Torus}
    (hl : 0 < l) (hb : 0 < b)
    (hs : ∀ j ∈ J, 0 < s j ∧ l*s j ≤ 1/100 ∧ s j ≤ b^(-(9/20:ℝ)))
    (hK : ∀ j ∈ J, (K j).rOut ≤ 1) (hη : ∀ j ∈ J, ‖η j‖ = 1)
    (hB : ∀ j ∈ J, |B j| * s j ≤ S j * √b)
    (hsep : ∀ j ∈ J, l * separation b ≤ flatDist x (Y j)) {t : Torus}
    (ht : flatDist t x ≤ l * separation b/2) :
    ‖(∑ j ∈ J, B j • profile l (s j) (K j) (η j) (Y j)) t‖ ≤
      2^3 * valueTailCost greenCost * (∑ j ∈ J, S j) * b^(-(1/10:ℝ)) := by
  rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
    prior_on_core hl hb (hs j hj).1 (hs j hj).2.1 (hK j hj) (hη j hj)
      (hs j hj).2.2 (hB j hj) (hsep j hj) ht)

theorem local_drift_bound (hl : 0 < l)
    (hu : ∀ t, ‖u t‖ ≤ F * b^((19/20:ℝ)))
    (hv : ∀ t, flatDist t x ≤ l * separation b/2 → ‖v t‖ ≤ G * b^(-(1/10:ℝ)))
    (hz : ∀ t, ‖z t‖ ≤ Q) (hcore : r*(1+K.rOut) ≤ separation b/2)
    (t : Torus) (ht : flatDist t x < l*r*(1+K.rOut)) :
    ‖(u+v+z) t‖ ≤ F * b^((19/20:ℝ)) + G * b^(-(1/10:ℝ)) + Q := by
  have hlt : flatDist t x ≤ l * separation b/2 := by
    linarith [mul_le_mul_of_nonneg_left hcore hl.le]
  rw [Pi.add_apply, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hu t) (hv t hlt))) (hz t))

def selfEnergyCost (b γ C D M : ℝ) :=
  M * (smoothingEnergyCost * b^(-(8:ℝ)) +
    periodicEnergyCost greenCost * ((D*C)^3 * b^(-6+γ)))

def familyEnergyCost (n : ℕ) (b P F E : ℝ) :=
  (n:ℝ) * (2*π * (P * τ b) * F +
    (E + ((n-1 : ℕ) : ℝ) * (crossValueCost * P * P * b^(-(27/10:ℝ)))))

theorem family_energy_cross {A r : ι → ℝ} {ξ : ι → Vec} {X : ι → Torus}
    (hl : 0 < l) (hb : 1 ≤ b) (hl' : l ≤ D/b) (hK : K.rOut ≤ 1/b^4)
    (hr : ∀ i ∈ I, 0 < r i) (hr' : ∀ i ∈ I, r i ≤ C*b^(-1+γ/3))
    (hs : ∀ i ∈ I, l*r i ≤ 1/100) (hcore : ∀ i ∈ I, r i * (1+K.rOut) ≤ separation b/2)
    (hξ : ∀ i ∈ I, ‖ξ i‖ = 1) (hA : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (hM : ∀ i ∈ I, A i ^ 2 * r i ^ 3 ≤ M)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (X i) (X j))
    (hu : SmoothSlice u) (hum : (∫ t, u t ∂dx) = 0) (hud : divergenceX u = 0)
    (hF : ∀ i ∈ I, ∀ t, flatDist t (X i) < l*r i*(1+K.rOut) → ‖u t‖ ≤ F) :
    let w := ∑ i ∈ I, A i • profile l (r i) K (ξ i) (X i)
    |energyPair l u w| +
      |(∫ t, ‖w t‖^2 ∂boxVolume l) - ∑ i ∈ I, CV * r i ^ 3 * A i ^ 2| ≤
      familyEnergyCost I.card b P F (selfEnergyCost b γ C D M) := by
  have hb' : 0 < b := by linarith
  have hk := kernel_radius_le_one hb hK
  have hd (i : ι) (hi : i ∈ I) : l*r i*(1+K.rOut) < 1/2 := by
    nlinarith [mul_pos hl (hr i hi), hs i hi]
  have hw (i : ι) (hi : i ∈ I) : SmoothSlice (A i • profile l (r i) K (ξ i) (X i)) :=
    (smooth_profile hl (hr i hi) (by linarith [hd i hi, mul_pos hl (hr i hi)] :
      l*r i*K.rOut < 1/2) (ξ i) (X i)).smul (A i)
  refine energy_cross_uniform (m := fun i => CV * r i ^ 3 * A i ^ 2)
    (U := 2*π * (P * τ b) * F) (E := selfEnergyCost b γ C D M)
    (D := crossValueCost * P * P * b^(-(27/10:ℝ))) hu hw ?_ ?_ ?_
  · intro i hi
    have hk₀ := K.rOut_pos
    have hp := mul_pos hl (hr i hi)
    have hF₀ := (norm_nonneg _).trans (hF i hi (X i) (by rw [flatDist_self]; positivity))
    exact (local_pair_bound hl (hr i hi) (hd i hi) (hξ i hi) hu hum hud (hF i hi) (A i)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA i hi) (by positivity)) hF₀)
  · intro i hi
    exact profile_energy_rate hl (hr i hi) hb (hs i hi) hl' (hr' i hi) hK (hξ i hi) (hM i hi) (X i)
  · intro i hi j hj hji
    rw [energyPair_comm]
    exact new_pair_energy hl hb' (hr i hi) (hd i hi) (hξ i hi)
      (hr j hj) (hs j hj) hk (hξ j hj) (hcore i hi) (hsep i hi j hj hji) (hA i hi) (hA j hj)

theorem familyEnergyCost_exact (hb : 0 < b) (n : ℕ) (P F G Q E : ℝ) :
    familyEnergyCost n b P (F * b^((19/20:ℝ)) + G * b^(-(1/10:ℝ)) + Q) E =
      (n:ℝ) * (2*π * P * (F * b^(-(11/20:ℝ)) + G * b^(-(8/5:ℝ)) + Q * b^(-(3/2:ℝ))) +
        (E + ((n-1 : ℕ) : ℝ) * (crossValueCost * P * P * b^(-(27/10:ℝ))))) := by
  rw [familyEnergyCost, ← (drift_exponents hb).1, ← (prior_new_exponents hb).1, ← τ_rpow hb]
  ring

def familyConstant (n : ℕ) (P F G Q C D M : ℝ) :=
  (n:ℝ) * (2*π * P * (F+G+Q) +
    (M * (smoothingEnergyCost + periodicEnergyCost greenCost * (D*C)^3) +
      ((n-1 : ℕ) : ℝ) * (crossValueCost * P * P)))

theorem familyEnergyCost_le (hb : 1 ≤ b) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hCD : 0 ≤ D*C) (hγ : 11/20 ≤ 6-γ) (n : ℕ) :
    familyEnergyCost n b P (F * b^((19/20:ℝ)) + G * b^(-(1/10:ℝ)) + Q)
      (selfEnergyCost b γ C D M) ≤ familyConstant n P F G Q C D M * b^(-(11/20:ℝ)) := by
  have hc := crossValueCost_pos
  have hp : 0 ≤ periodicEnergyCost greenCost := by
    have h := greenCost_nonneg 0
    unfold periodicEnergyCost
    positivity
  have he : selfEnergyCost b γ C D M ≤
      M * (smoothingEnergyCost + periodicEnergyCost greenCost * (D*C)^3) * b^(-(11/20:ℝ)) := by
    rw [selfEnergyCost, mul_assoc M]
    apply mul_le_mul_of_nonneg_left _ hM
    simpa only [mul_one] using defect_rate_le hb smoothingEnergyCost_nonneg hp
      (show 0 ≤ (D*C)^3 by positivity) zero_le_one (by norm_num : (11/20:ℝ) ≤ 8) hγ
  have hpow {p : ℝ} (h : 11/20 ≤ p) : b^(-p) ≤ b^(-(11/20:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg h)
  rw [familyEnergyCost_exact (by linarith : 0 < b), familyConstant, mul_assoc (n:ℝ), add_mul,
    mul_assoc (2*π*P), add_mul, add_mul, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hpow (p := 8/5) (by norm_num)) hG))
      (mul_le_mul_of_nonneg_left (hpow (p := 3/2) (by norm_num)) hQ)) (by positivity))
    (add_le_add he ?_)) (by positivity)
  rw [mul_assoc ((n-1:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow (p := 27/10) (by norm_num))
    (by positivity : 0 ≤ crossValueCost*P*P)) (by positivity : 0 ≤ ((n-1:ℕ):ℝ))

/-- 不引入全域尾部对数。旧场只在每个新输入的支撑球上使用。 -/
theorem family_energy_rate {A r : ι → ℝ} {ξ : ι → Vec} {X : ι → Torus}
    (hl : 0 < l) (hb : 1 ≤ b) (hl' : l ≤ D/b) (hK : K.rOut ≤ 1/b^4)
    (hr : ∀ i ∈ I, 0 < r i) (hr' : ∀ i ∈ I, r i ≤ C*b^(-1+γ/3))
    (hs : 100*(D*C) ≤ b^(2-γ/3)) (hgap : 4*C ≤ b^(9/10-γ/3))
    (hξ : ∀ i ∈ I, ‖ξ i‖ = 1) (hA : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (hM : ∀ i ∈ I, A i ^ 2 * r i ^ 3 ≤ M)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (X i) (X j))
    (hu : SmoothSlice (u+v+z)) (hum : (∫ t, (u+v+z) t ∂dx) = 0)
    (hud : divergenceX (u+v+z) = 0)
    (hF : ∀ t, ‖u t‖ ≤ F * b^((19/20:ℝ)))
    (hG : ∀ i ∈ I, ∀ t, flatDist t (X i) ≤ l * separation b/2 → ‖v t‖ ≤ G * b^(-(1/10:ℝ)))
    (hz : ∀ t, ‖z t‖ ≤ Q) (hγ : 11/20 ≤ 6-γ) :
    let w := ∑ i ∈ I, A i • profile l (r i) K (ξ i) (X i)
    |energyPair l (u+v+z) w| +
      |(∫ t, ‖w t‖^2 ∂boxVolume l) - ∑ i ∈ I, CV * r i ^ 3 * A i ^ 2| ≤
      familyConstant I.card P F G Q C D M * b^(-(11/20:ℝ)) := by
  have hb' : 0 < b := by linarith
  have hk := kernel_radius_le_one hb hK
  have hsmall := fun i hi => small_profile_of_radius hl (hr i hi) hb' hl' (hr' i hi) hs
  have hcore := fun i hi => core_gap_of_radius hb' (hr i hi) hk (hr' i hi) hgap
  refine (family_energy_cross hl hb hl' hK hr hr' hsmall hcore hξ hA hM hsep hu hum hud
    (fun i hi => local_drift_bound hl hF (hG i hi) hz (hcore i hi))).trans ?_
  rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp [familyEnergyCost, familyConstant]
  have hp := nonneg_of_mul_nonneg_left ((show 0 ≤ |A i| * r i ^ 3 by
    have := hr i hi
    positivity).trans (hA i hi)) (τ_pos hb')
  have hm := (mul_nonneg (sq_nonneg _) (pow_pos (hr i hi) _).le).trans (hM i hi)
  have hgt := (norm_nonneg _).trans (hG i hi (X i) (by
    rw [flatDist_self]
    have := separation_pos hb'
    positivity))
  have hg := nonneg_of_mul_nonneg_left hgt (Real.rpow_pos_of_pos hb' _)
  have hD : 0 < D := (mul_pos hl hb').trans_le ((le_div_iff₀ hb').mp hl')
  have hC := nonneg_of_mul_nonneg_left ((hr i hi).le.trans (hr' i hi)) (Real.rpow_pos_of_pos hb' _)
  exact familyEnergyCost_le hb hp hg ((norm_nonneg _).trans (hz 0)) hm (mul_nonneg hD.le hC) hγ _

end CriticalNS.Pulse
