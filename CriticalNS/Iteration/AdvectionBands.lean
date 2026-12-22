module

public import CriticalNS.Correction.LocalizedCorrection
public import CriticalNS.Iteration.EnergySwitches
public import CriticalNS.Iteration.InnerAdvection
public import CriticalNS.Iteration.PulseFamilies
public import CriticalNS.Scales.Exponents
public import CriticalNS.Vortex.OrbitGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized Budgets, Orbit Pulse Families, and Dyadic Advection Sums

Monograph chapter `CriticalNS.Iteration.AdvectionBands` consolidating 12 topological layer sections.
-/

public section
noncomputable section

section Shard_LocalizedBudget

/-! Logarithms and inverse layer widths are accounted for separately. The inverse relative width of layers 13 through 17 is exactly 20(n+1)(n+2). -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

variable (pace : Pace)

open Scale Bogovskii Radial
open scoped Real

variable {D ℓ i j P Q : ℝ} {N n : ℕ}

theorem layerFactor_ref_sharp (hN : 2 ≤ N) (n : ℕ) :
    layerFactor n 13 17 ≤ refLayerScale * m N n ^ shellExp := by
  have h₂ : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn2 : (n + 2 : ℝ) ≤ m N n := by unfold m; linarith
  have hpow : (n + 2 : ℝ) ^ shellExp ≤ m N n ^ shellExp :=
    Real.rpow_le_rpow (by positivity) hn2 shellExp_pos.le
  have hz := (Radial.inv_zeta_rpow n).trans
    (mul_le_mul_of_nonneg_left hpow zetaFactor_pos.le)
  rw [layerFactor, mul_inv, show ((17 : ℝ) - 13)⁻¹ = 1 / 4 by norm_num]
  refine (mul_le_mul_of_nonneg_left hz (by norm_num)).trans_eq ?_
  unfold zetaFactor refLayerScale
  ring

theorem layerFactor_ref_scale (hN : 2 ≤ N) (n : ℕ) :
    layerFactor n 13 17 ≤ refLayerScale * m N n ^ 2 := by
  have h₂ : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm : (1 : ℝ) ≤ m N n := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (layerFactor_ref_sharp hN n).trans ?_
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hm (by push_cast; exact shellExp_le_two))
    refLayerScale_pos.le

@[expose] def lerayDepth (D ℓ : ℝ) := 1 + Real.log (D/ℓ) / Real.log 2

theorem lerayDepth_ge_one (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) : 1 ≤ lerayDepth D ℓ :=
  le_add_of_nonneg_right (div_nonneg (Real.log_nonneg ((one_le_div hℓ).mpr hℓD))
    (Real.log_nonneg (by norm_num)))

private theorem lerayDepth_dyadic (hD : 0 < D) (k : ℕ) :
    lerayDepth D (D/2^k) = (k:ℝ)+1 := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [lerayDepth,show D/(D/2^k) = 2^k by field_simp,Real.log_pow,
    mul_div_cancel_right₀ _ h.ne',add_comm]

@[expose] def lerayJetBase (c : ℝ) := lerayBandCost + 2*c*curlBandCost

private theorem lerayJetBase_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ lerayJetBase c :=
  add_nonneg lerayBandCost_nonneg (mul_nonneg (by positivity) curlBandCost_nonneg)

private theorem lerayJetLog_depth (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) {c : ℝ} (hc : 0 ≤ c) :
    lerayJetLog D ℓ c ≤ lerayJetBase c * lerayDepth D ℓ := by
  rw [lerayJetBase,add_mul,mul_comm lerayBandCost]
  exact add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg (by positivity) curlBandCost_nonneg)
    (lerayDepth_ge_one hℓ hℓD))

@[expose] def loczPeakBase := √3 * lerayJetBase (√6) * rawJetMax Radial.cost curlTopFactor

@[expose] def loczMassBase := max 9 (3 * lerayJetBase 3) * rawJetMax Radial.cost curlMassFactor

theorem loczPeakBase_nonneg : 0 ≤ loczPeakBase :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (lerayJetBase_nonneg (Real.sqrt_nonneg _)))
    (rawJetMax_nonneg cost_nonneg curlTopFactor_nonneg)

theorem loczMassBase_nonneg : 0 ≤ loczMassBase :=
  mul_nonneg (le_max_of_le_left (by norm_num)) (rawJetMax_nonneg cost_nonneg curlMassFactor_nonneg)

private theorem rawPeakCost_depth (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) :
    rawPeakCost D ℓ ≤ √3 * lerayJetBase (√6) * lerayDepth D ℓ := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (lerayJetLog_depth hℓ hℓD (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

private theorem rawMassCost_depth (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) :
    rawMassCost D ℓ ≤ max 9 (3 * lerayJetBase 3) * lerayDepth D ℓ := by
  have h := lerayDepth_ge_one hℓ hℓD
  rw [max_mul_of_nonneg _ _ (zero_le_one.trans h),mul_assoc]
  exact max_le_max (le_mul_of_one_le_right (by norm_num) h)
    (mul_le_mul_of_nonneg_left (lerayJetLog_depth hℓ hℓD (by norm_num)) (by norm_num))

private theorem loczPeakCost_layer (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) (hP : 0 ≤ P) :
    loczPeakCost D ℓ P (layerCutCost n i j) ≤
      loczPeakBase * lerayDepth D ℓ * layerFactor n i j ^ 3 * P := by
  have hl := rawPeakCost_depth hℓ hℓD
  have hr := rawJetMax_layer n hi hij hj curlTopFactor_nonneg
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hl hr
    (rawJetMax_nonneg (layerCutCost_nonneg n hij) curlTopFactor_nonneg)
    ((rawPeakCost_nonneg hℓ hℓD).trans hl)) hP).trans_eq ?_
  unfold loczPeakBase
  ring

private theorem loczMassCost_layer (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) (P : ℝ) (hQ : 0 ≤ Q) :
    loczMassCost D ℓ P Q (layerCutCost n i j) ≤
      loczMassBase * lerayDepth D ℓ * layerFactor n i j ^ 3 * max Q (π*4/3*P) := by
  have hl := rawMassCost_depth hℓ hℓD
  have hr := rawJetMax_layer n hi hij hj curlMassFactor_nonneg
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hl hr
    (rawJetMax_nonneg (layerCutCost_nonneg n hij) curlMassFactor_nonneg)
    ((rawMassCost_nonneg _ _).trans hl)) (le_max_of_le_left hQ)).trans_eq ?_
  unfold loczMassBase
  ring

theorem lerayDepth_step {d g q : ℝ} {k : ℕ} (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hm : 1 ≤ m N n) (hlo : η (pace.B N n) q ≤ (1/pace.L d g N n)/2^k) :
    lerayDepth (1/pace.L d g N n) ((1/pace.L d g N n)/2^k) ≤ depthCost d g q * m N n ^ 4 := by
  rw [lerayDepth_dyadic (one_div_pos.mpr (pace.L_pos hd _ _ _))]
  exact pace.depth_le hd hg hq hm hlo

theorem loczPeakCost_scale {A : ℝ} (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    loczPeakCost D ℓ P (layerCutCost n 13 17) ≤ loczPeakBase * A * refLayerScale^3 * m N n ^ 10 * P := by
  have hm := (zero_le_one.trans (lerayDepth_ge_one hℓ hℓD)).trans hA
  have hf := layerFactor_pos n (by norm_num : (13:ℝ) < 17)
  have hb := loczPeakBase_nonneg
  have hlo := layerFactor_ref_scale hN n
  refine (loczPeakCost_layer n (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num) hℓ hℓD hP).trans ?_
  calc
    _ ≤ loczPeakBase * (A * m N n ^ 4) * (refLayerScale * m N n ^ 2)^3 * P := by gcongr
    _ = _ := by ring

theorem loczMassCost_scale {A : ℝ} (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (P : ℝ) (hQ : 0 ≤ Q) :
    loczMassCost D ℓ P Q (layerCutCost n 13 17) ≤
      loczMassBase * A * refLayerScale^3 * m N n ^ 10 * max Q (π*4/3*P) := by
  have hm := (zero_le_one.trans (lerayDepth_ge_one hℓ hℓD)).trans hA
  have hf := layerFactor_pos n (by norm_num : (13:ℝ) < 17)
  have hb := loczMassBase_nonneg
  have hlo := layerFactor_ref_scale hN n
  have hp : 0 ≤ max Q (π*4/3*P) := le_max_of_le_left hQ
  refine (loczMassCost_layer n (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num) hℓ hℓD P hQ).trans ?_
  calc
    _ ≤ loczMassBase * (A * m N n ^ 4) * (refLayerScale * m N n ^ 2)^3 * max Q (π*4/3*P) := by gcongr
    _ = _ := by ring

end CriticalNS.Fourier

end Shard_LocalizedBudget

section Shard_PulseEnergyCross

/-!
Cross-energies among prior pulses, new pulses, and corrections. Far-field constraints are imposed only on the pre-projected input balls.
The preliminary bound retains the kernel width, the geometric ratio, and the actual pulse count.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale
open scoped Real

variable {l r s b d A B P Q S F G M γ C D : ℝ} {K : Hill.Kernel}
  {ξ : Vec} {u v z : Slice} {x y : Torus}

theorem core_gap_of_radius (hb : 0 < b) (hr : 0 < r) (hK : K.rOut ≤ 1)
    (hr' : r ≤ C*b^(-1+γ/3)) (hg : 4*C ≤ b^(1-separationExp-γ/3)) :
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

private theorem prior_on_core (hl : 0 < l) (hb : 0 < b)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    (hs₀ : s ≤ b^(-ρ_s)) (hB : |B| * s ≤ S * √b)
    (hsep : l * separation b ≤ flatDist x y) {t : Torus}
    (ht : flatDist t x ≤ l * separation b/2) :
    ‖(B • profile l s K ξ y) t‖ ≤
      2^3 * valueTailCost greenCost * S * b^smallCoreExp := by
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
    (hs : ∀ j ∈ J, 0 < s j ∧ l*s j ≤ 1/100 ∧ s j ≤ b^(-ρ_s))
    (hK : ∀ j ∈ J, (K j).rOut ≤ 1) (hη : ∀ j ∈ J, ‖η j‖ = 1)
    (hB : ∀ j ∈ J, |B j| * s j ≤ S j * √b)
    (hsep : ∀ j ∈ J, l * separation b ≤ flatDist x (Y j)) {t : Torus}
    (ht : flatDist t x ≤ l * separation b/2) :
    ‖(∑ j ∈ J, B j • profile l (s j) (K j) (η j) (Y j)) t‖ ≤
      2^3 * valueTailCost greenCost * (∑ j ∈ J, S j) * b^smallCoreExp := by
  rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
    prior_on_core hl hb (hs j hj).1 (hs j hj).2.1 (hK j hj) (hη j hj)
      (hs j hj).2.2 (hB j hj) (hsep j hj) ht)

private theorem local_drift_bound (hl : 0 < l)
    (hu : ∀ t, ‖u t‖ ≤ F * b^driftVelExp)
    (hv : ∀ t, flatDist t x ≤ l * separation b/2 → ‖v t‖ ≤ G * b^smallCoreExp)
    (hz : ∀ t, ‖z t‖ ≤ Q) (hcore : r*(1+K.rOut) ≤ separation b/2)
    (t : Torus) (ht : flatDist t x < l*r*(1+K.rOut)) :
    ‖(u+v+z) t‖ ≤ F * b^driftVelExp + G * b^smallCoreExp + Q := by
  have hlt : flatDist t x ≤ l * separation b/2 := by
    linarith [mul_le_mul_of_nonneg_left hcore hl.le]
  rw [Pi.add_apply, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hu t) (hv t hlt))) (hz t))

@[expose] def selfEnergyCost (b γ C D M : ℝ) :=
  M * (smoothingEnergyCost * b^(-(8:ℝ)) +
    periodicEnergyCost greenCost * ((D*C)^3 * b^(-6+γ)))

@[expose] def familyEnergyCost (n : ℕ) (b P F E : ℝ) :=
  (n:ℝ) * (2*π * (P * τ b) * F +
    (E + ((n-1 : ℕ) : ℝ) * (crossValueCost * P * P * b^(-pairValueDecay))))

private theorem family_energy_cross {A r : ι → ℝ} {ξ : ι → Vec} {X : ι → Torus}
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
    (D := crossValueCost * P * P * b^(-pairValueDecay)) hu hw ?_ ?_ ?_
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

private theorem familyEnergyCost_exact (hb : 0 < b) (n : ℕ) (P F G Q E : ℝ) :
    familyEnergyCost n b P (F * b^driftVelExp + G * b^smallCoreExp + Q) E =
      (n:ℝ) * (2*π * P * (F * b^(-driftEnergyDecay) + G * b^(-smallPriorVelDecay) + Q * b^(-(3/2:ℝ))) +
        (E + ((n-1 : ℕ) : ℝ) * (crossValueCost * P * P * b^(-pairValueDecay)))) := by
  rw [familyEnergyCost, ← (drift_exponents hb).1, ← (prior_new_exponents hb).1, ← τ_rpow hb]
  ring

@[expose] def familyConstant (n : ℕ) (P F G Q C D M : ℝ) :=
  (n:ℝ) * (2*π * P * (F+G+Q) +
    (M * (smoothingEnergyCost + periodicEnergyCost greenCost * (D*C)^3) +
      ((n-1 : ℕ) : ℝ) * (crossValueCost * P * P)))

theorem familyEnergyCost_le (hb : 1 ≤ b) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hCD : 0 ≤ D*C) (hγ : driftEnergyDecay ≤ 6-γ) (n : ℕ) :
    familyEnergyCost n b P (F * b^driftVelExp + G * b^smallCoreExp + Q)
      (selfEnergyCost b γ C D M) ≤ familyConstant n P F G Q C D M * b^(-driftEnergyDecay) := by
  have hc := crossValueCost_pos
  have hp : 0 ≤ periodicEnergyCost greenCost := by
    have h := greenCost_nonneg 0
    unfold periodicEnergyCost
    positivity
  have he : selfEnergyCost b γ C D M ≤
      M * (smoothingEnergyCost + periodicEnergyCost greenCost * (D*C)^3) * b^(-driftEnergyDecay) := by
    rw [selfEnergyCost, mul_assoc M]
    apply mul_le_mul_of_nonneg_left _ hM
    simpa only [mul_one] using defect_rate_le hb smoothingEnergyCost_nonneg hp
      (show 0 ≤ (D*C)^3 by positivity) zero_le_one Scale.driftEnergyDecay_le_eight hγ
  have hpow {p : ℝ} (h : driftEnergyDecay ≤ p) : b^(-p) ≤ b^(-driftEnergyDecay) :=
    Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg h)
  rw [familyEnergyCost_exact (by linarith : 0 < b), familyConstant, mul_assoc (n:ℝ), add_mul,
    mul_assoc (2*π*P), add_mul, add_mul, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hpow Scale.driftEnergyDecay_le_smallPriorVelDecay) hG))
      (mul_le_mul_of_nonneg_left (hpow Scale.driftEnergyDecay_le_three_halves) hQ)) (by positivity))
    (add_le_add he ?_)) (by positivity)
  rw [mul_assoc ((n-1:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hpow Scale.driftEnergyDecay_le_pairValueDecay)
    (by positivity : 0 ≤ crossValueCost*P*P)) (by positivity : 0 ≤ ((n-1:ℕ):ℝ))

/-! No global tail logarithm is introduced; the prior field is used only on the support ball of each new input. -/
private theorem family_energy_rate {A r : ι → ℝ} {ξ : ι → Vec} {X : ι → Torus}
    (hl : 0 < l) (hb : 1 ≤ b) (hl' : l ≤ D/b) (hK : K.rOut ≤ 1/b^4)
    (hr : ∀ i ∈ I, 0 < r i) (hr' : ∀ i ∈ I, r i ≤ C*b^(-1+γ/3))
    (hs : 100*(D*C) ≤ b^(2-γ/3)) (hgap : 4*C ≤ b^(1-separationExp-γ/3))
    (hξ : ∀ i ∈ I, ‖ξ i‖ = 1) (hA : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (hM : ∀ i ∈ I, A i ^ 2 * r i ^ 3 ≤ M)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (X i) (X j))
    (hu : SmoothSlice (u+v+z)) (hum : (∫ t, (u+v+z) t ∂dx) = 0)
    (hud : divergenceX (u+v+z) = 0)
    (hF : ∀ t, ‖u t‖ ≤ F * b^driftVelExp)
    (hG : ∀ i ∈ I, ∀ t, flatDist t (X i) ≤ l * separation b/2 → ‖v t‖ ≤ G * b^smallCoreExp)
    (hz : ∀ t, ‖z t‖ ≤ Q) (hγ : driftEnergyDecay ≤ 6-γ) :
    let w := ∑ i ∈ I, A i • profile l (r i) K (ξ i) (X i)
    |energyPair l (u+v+z) w| +
      |(∫ t, ‖w t‖^2 ∂boxVolume l) - ∑ i ∈ I, CV * r i ^ 3 * A i ^ 2| ≤
      familyConstant I.card P F G Q C D M * b^(-driftEnergyDecay) := by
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

end Shard_PulseEnergyCross

section Shard_AdvectionBase

/-! Prior-field data and the two classes of active bands for the localized advection term. Local masses preserve the B^(-1/2) factor from energy,
whereas global masses and gradients consume only the B^(1/2) factor supplied by the Laplacian mass. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Scale CriticalNS.Scheme HarmonicMean
open scoped Real

variable {D R B C d P Q : ℝ} {n : ℕ} {u v z : Slice}

@[expose] def innerOldCost (C : ℝ) := √(π * 4/3 * C)
@[expose] def outerOldCost (n : ℕ) (C : ℝ) := outerConstant n * √C

theorem innerOldCost_nonneg (C : ℝ) : 0 ≤ innerOldCost C := Real.sqrt_nonneg _

theorem outerOldCost_nonneg (n : ℕ) (C : ℝ) : 0 ≤ outerOldCost n C :=
  mul_nonneg (outerConstant_nonneg n) (Real.sqrt_nonneg _)

structure AdvectionBase (n : ℕ) (D R B C : ℝ) (v : Slice) : Prop where
  smooth : SmoothSlice v
  mean : (∫ x, v x ∂dx) = 0
  div : divergenceX v = 0
  mass : physicalL1 D v ≤ localVelocityCost D R * √B * R^2
  slope : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ velocityGradientCost * √B * R
  inner : localBoxMass D (R/D) v ≤ innerOldCost C * (√B)⁻¹ * R^2
  outer : ∀ x, layer n R 2 ≤ D * flatDist x 0 →
    ‖v x‖ + R * ‖spatialGradient D v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R

private theorem advectionBase_of_energy (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (hb : 0 < B)
    (hc : 0 ≤ C) (hv : SmoothSlice v) (hvμ : (∫ x, v x ∂dx) = 0) (hv₀ : divergenceX v = 0)
    (hω : ∀ x, layer n R 1 / D < flatDist x 0 → curlX v x = 0)
    (hΔ : physicalL1 D (physicalLaplace D v) ≤ √B) (he : physicalEnergy D v ≤ C/B * R) :
    AdvectionBase n D R B C v := by
  have hD : 0 < D := by linarith
  have hs : R/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have h₁ := (layer_bounds n hR hD (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).2
  obtain ⟨hm,hg⟩ := vlocalone hD hR hs hv hvμ hv₀ (fun x hx => hω x (h₁.trans_lt hx)) hΔ
  refine ⟨hv,hvμ,hv₀,hm,hg,?_,?_⟩
  · refine (vradius hD hR hs hv.continuous (div_nonneg hc hb.le) he).trans_eq ?_
    rw [innerOldCost,← mul_div_assoc,Real.sqrt_div (by positivity),div_eq_mul_inv]
  · intro x hx
    rw [physicalEnergy_eq hD] at he
    refine (vouter_energy n hR hr hv hv₀ hω hx he).trans_eq ?_
    rw [Real.sqrt_div hc]
    simp only [outerOldCost,div_eq_mul_inv,mul_assoc]

theorem band_unprojected (hD : 0 < D) (hd : 0 < d) (hB : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : VelocityBounds D d B P Q z) :
    LocalizedBounds D d (P * bandPeak B d) (Q * bandMass B d) z where
  smooth := h.smooth
  mean := h.mean
  solenoidal := h.solenoidal
  value x := (h.value hD hd hB hP x).trans_eq (by rw [bandPeak,div_eq_mul_inv,mul_assoc])
  gradient x := (h.gradient hD hd hB hP x).trans_eq (by rw [bandPeak]; field_simp)
  mass := (le_add_of_nonneg_right (mul_nonneg hd.le (directionalMass_nonneg hD _))).trans
    (h.one_mass hD hd hQ)
  gradientMass := (integral_gradient_le D hD h.smooth).trans
    ((h.gradient_one hD hd hQ).trans_eq (by rw [bandMass]; field_simp))
  laplace := (h.laplace_one hD hd hQ).trans_eq (by rw [bandMass]; field_simp)

private theorem band_localized_small (hh : LocalizedBand D R B d P Q u) (hd : 0 < d) (hdR : d ≤ R)
    (hQ : 0 ≤ Q) : LocalizedBounds D d (P * bandPeak B d) (Q * bandMass B d) u := by
  unfold LocalizedBand at hh
  rw [min_eq_left hdR] at hh
  exact hh.mono hd le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) hQ)

theorem advectionBase_of_shell (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (hb : 0 < B)
    {E : ℝ → ℝ} {a c t : ℝ} (hE : LipEnergy E) (hc : 0 < c)
    (hv : SmoothSlice v) (hvμ : (∫ x, v x ∂dx) = 0) (hv₀ : divergenceX v = 0)
    (hω : ∀ x, beta n * R / D < flatDist x 0 → curlX v x = 0)
    (hΔ : physicalL1 D (physicalLaplace D v) ≤ √B)
    (he : physicalEnergy D v ≤ energyTime E B a t) (hs : R = shellRadius E c B a t) :
    AdvectionBase n D R B (√(supEnergy E) / c) v := by
  refine advectionBase_of_energy n hR hr hb (by positivity) hv hvμ hv₀ ?_ hΔ ?_
  · intro x hx
    apply hω
    rw [← layer_zero]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right ((layer_strict n hR).monotone zero_le_one)
      (by linarith)) hx
  · rw [energy_radius_eq hE.nonneg hc hb,← hs] at he
    rw [div_div]
    exact he.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (le_supEnergy hE _)) (by positivity)) hR.le)

end CriticalNS.Fourier

end Shard_AdvectionBase

section Shard_OrbitPulseFamily

/-!
Expand rotated orbits into paired indices, with 24 copies per representative.
Energy, compensating-kernel lower bounds, and separation conditions are determined by the same index set and the geometry at the same instant.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Rotations Energy
open scoped Real

variable {ι κ : Type*} {I : Finset ι} {J : ι → Finset κ}
  {A r : ι → ℝ} {ξ : ι → Vec} {X : ι → Torus} {K : Hill.Kernel} {u v z : Slice}
  {l b d P F G Q M γ C D : ℝ}

@[expose] def copies (I : Finset ι) := I ×ˢ (Finset.univ : Finset Gamma)

theorem copies_mem {p : ι × Gamma} : p ∈ copies I ↔ p.1 ∈ I := by
  simp [copies]

theorem copies_card (I : Finset ι) : (copies I).card = I.card * 24 := by
  simp [copies]

private theorem copies_separated
    (hself : ∀ i ∈ I, ∀ g : Gamma, g ≠ 1 → d ≤ flatDist (X i) (act g (X i)))
    (hpair : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∀ g : Gamma, d ≤ flatDist (X i) (act g (X k))) :
    ∀ p ∈ copies I, ∀ q ∈ copies I, q ≠ p →
      d ≤ flatDist (act p.2 (X p.1)) (act q.2 (X q.1)) := by
  rintro ⟨i,g⟩ hi ⟨k,h⟩ hk hne
  have hi' := copies_mem.mp hi
  have hk' := copies_mem.mp hk
  dsimp only at hi' hk' ⊢
  rw [← flatDist_act g⁻¹, act_inv_act, ← act_mul]
  by_cases he : i = k
  · subst k
    exact hself i hi' _ (fun he => hne (Prod.ext rfl (inv_mul_eq_one.mp he).symm))
  exact hpair i hi' k hk' he _

theorem copies_of_placement {U : Finset ι} {T : ι → Set ℝ} {a e : ι → κ → ℝ}
    {d' : ℝ} {Y : ι → ℝ → Torus} {Z : κ → ℝ → Torus} {t : ℝ}
    (h : FamilyApart U J T a e d d' Y Z)
    (hI : ∀ i ∈ I, i ∈ U ∧ t ∈ T i) :
    ∀ p ∈ copies I, ∀ q ∈ copies I, q ≠ p →
      d ≤ flatDist (act p.2 (Y p.1 t)) (act q.2 (Y q.1 t)) := by
  refine copies_separated (X := fun i => Y i t) ?_ ?_
  · intro i hi g hg
    simpa only [act_one] using
      h.1 i (hI i hi).1 t (hI i hi).2 1 g (Ne.symm hg)
  · intro i hi k hk hik g
    simpa only [act_one] using h.2.1 i (hI i hi).1 k (hI k hk).1 hik t
      ⟨(hI i hi).2, (hI k hk).2⟩ 1 g

theorem orbit_sum_profiles (I : Finset ι) (l : ℝ) (r A : ι → ℝ) (K : Hill.Kernel)
    (ξ : ι → Vec) (X : ι → Torus) :
    (∑ i ∈ I, pulseOrbit (periodVelocity (l*r i) K) (ξ i) (X i) (A i)) =
    ∑ p ∈ copies I, A p.1 • profile l (r p.1) K (rotate p.2 (ξ p.1)) (act p.2 (X p.1)) := by
  funext t
  simp only [copies, Finset.sum_product, Finset.sum_apply, pulseOrbit, Pi.smul_apply, profile]

theorem orbit_sum_nominal (I : Finset ι) (r A : ι → ℝ) :
    (∑ i ∈ I, nominal orbitCount CV (r i) (A i)) =
      ∑ p ∈ copies I, CV * r p.1 ^ 3 * A p.1 ^ 2 := by
  rw [copies, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nominal, orbitCount]
  ring

private theorem rotated_core_bound (he : Equivariant u) {x : Torus}
    (h : ∀ t, flatDist t x < d → ‖u t‖ ≤ F) (g : Gamma) (t : Torus)
    (ht : flatDist t (act g x) < d) : ‖u t‖ ≤ F := by
  have hx := flatDist_act g⁻¹ t (act g x)
  rw [act_inv_act] at hx
  have hb := h _ (hx.trans_lt ht)
  rwa [he, LinearIsometryEquiv.norm_map] at hb

theorem orbit_family_energy (hl : 0 < l) (hb : 1 ≤ b) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4)
    (hr : ∀ i ∈ I, 0 < r i) (hr' : ∀ i ∈ I, r i ≤ C*b^(-1+γ/3))
    (hs : ∀ i ∈ I, l*r i ≤ 1/100) (hcore : ∀ i ∈ I, r i * (1+K.rOut) ≤ separation b/2)
    (hξ : ∀ i ∈ I, ‖ξ i‖ = 1) (hA : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (hM : ∀ i ∈ I, A i ^ 2 * r i ^ 3 ≤ M)
    (hsep : ∀ p ∈ copies I, ∀ q ∈ copies I, q ≠ p →
      l * separation b ≤ flatDist (act p.2 (X p.1)) (act q.2 (X q.1)))
    (hu : SmoothSlice u) (he : Equivariant u) (hud : divergenceX u = 0)
    (hF : ∀ i ∈ I, ∀ t, flatDist t (X i) < l*r i*(1+K.rOut) → ‖u t‖ ≤ F) :
    let w := ∑ i ∈ I, pulseOrbit (periodVelocity (l*r i) K) (ξ i) (X i) (A i)
    |energyPair l u w| +
      |(∫ t, ‖w t‖^2 ∂boxVolume l) - ∑ i ∈ I, nominal orbitCount CV (r i) (A i)| ≤
      familyEnergyCost (I.card*24) b P F (selfEnergyCost b γ C D M) := by
  dsimp only
  rw [orbit_sum_profiles, orbit_sum_nominal, ← copies_card I]
  refine family_energy_cross (I := copies I) (A := fun p => A p.1) (r := fun p => r p.1)
    (ξ := fun p => rotate p.2 (ξ p.1)) (X := fun p => act p.2 (X p.1)) hl hb hl' hK
    (fun p hp => hr p.1 (copies_mem.mp hp)) (fun p hp => hr' p.1 (copies_mem.mp hp))
    (fun p hp => hs p.1 (copies_mem.mp hp)) (fun p hp => hcore p.1 (copies_mem.mp hp))
    (fun p hp => ((rotate p.2).norm_map _).trans (hξ p.1 (copies_mem.mp hp)))
    (fun p hp => hA p.1 (copies_mem.mp hp)) (fun p hp => hM p.1 (copies_mem.mp hp))
    hsep hu he.integral_eq_zero hud ?_
  exact fun p hp => rotated_core_bound he (hF p.1 (copies_mem.mp hp)) p.2

theorem copies_count (hI : I.card ≤ 4) : (copies I).card ≤ 96 := by
  rw [copies_card]
  omega

private theorem orbit_packet (l b : ℝ) (I : Finset ι) (A r : ι → ℝ) (K : Hill.Kernel)
    (ξ : ι → Vec) (X : ι → Torus) (z : Slice) :
    packet b l (copies I) (fun p => A p.1)
      (fun p => profile l (r p.1) K (rotate p.2 (ξ p.1)) (act p.2 (X p.1))) z =
    Scale.U b l • ((∑ i ∈ I, pulseOrbit (periodVelocity (l*r i) K) (ξ i) (X i) (A i)) + z) := by
  rw [orbit_sum_profiles]
  funext t
  simp only [packet, Pi.smul_apply, Pi.add_apply, Finset.sum_apply]

theorem orbit_compensation_core {s e δ η p : ℝ} {W : Finset ℤ}
    (hb : 1 ≤ b) (hl : 0 < l) (hK : K.rOut ≤ 1/4)
    (hc : valueTailCost greenCost ≤ C) (hsize : 2*loss C/coreFactor ≤ b)
    (hfine : √3 * greenCost 0 * (l/b)^3 ≤ 1/4)
    (hη : 0 < η) (hs : η ≤ 1/16) (he : 1 ≤ e) (hd : min e 1 ≤ δ)
    (hp : p ≤ 1/16) (hg : adjacent s ⊆ W) (hcount : I.card ≤ 4)
    (hr : ∀ i ∈ I, l * r i ≤ 1/100) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (hamp : ∀ i ∈ I, 0 ≤ A i ∧ 0 < r i ∧ A i * r i ^ 3 ≤ C * τ b)
    (hsep : ∀ i ∈ copies I, ∀ j ∈ copies I, j ≠ i →
      l * separation b ≤ flatDist (act i.2 (X i.1)) (act j.2 (X j.1)))
    (hz : ∀ x, ‖z x‖ ≤ C)
    (hcomp : ∀ j ∈ W, let a := compAmp orbitCount CV (τ b) (fill η e δ p) window s j
      0 < a → ∃ i ∈ I, A i = a ∧ r i = b⁻¹) :
    let w := ∑ i ∈ I, pulseOrbit (periodVelocity (l*r i) K) (ξ i) (X i) (A i)
    ∃ y : Torus, ∀ x, flatDist x y ≤ l/b/4 →
      coreFactor * (b^2/l) ≤ ‖(Scale.U b l • (w+z)) x‖ := by
  classical
  dsimp only
  rw [← orbit_packet]
  refine profile_compensation_core (I := copies I) (amps := fun p => A p.1)
    (rad := fun p => r p.1) (dirs := fun p => rotate p.2 (ξ p.1))
    (center := fun p => act p.2 (X p.1)) hb hl hK hc hsize hfine hη hs he hd hp hg
    (copies_count hcount) (fun p hp => hr p.1 (copies_mem.mp hp))
    (fun p hp => ((rotate p.2).norm_map _).trans (hξ p.1 (copies_mem.mp hp)))
    (fun p hp => hamp p.1 (copies_mem.mp hp)) hsep hz ?_
  intro j hj a ha
  obtain ⟨i, hi, hi'⟩ := hcomp j hj ha
  exact ⟨(i,1), copies_mem.mpr hi, hi'⟩

theorem orbit_packet_upper (hb : 1 ≤ b) (hl : 0 < l) (hK : K.rOut ≤ 1)
    (hc : valueTailCost greenCost ≤ C) (hcount : I.card ≤ 4)
    (hr : ∀ i ∈ I, 0 < r i ∧ l * r i ≤ 1/100) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (hamp : ∀ i ∈ I, 0 ≤ A i ∧ A i ≤ C * (τ b)⁻¹)
    (X : ι → Torus) (hz : ∀ x, ‖z x‖ ≤ C) (x : Torus) :
    let w := ∑ i ∈ I, pulseOrbit (periodVelocity (l*r i) K) (ξ i) (X i) (A i)
    ‖(Scale.U b l • (w+z)) x‖ ≤ (96*C^2+C) * (b^2/l) := by
  dsimp only
  rw [← orbit_packet]
  exact profile_packet_upper (I := copies I) (amps := fun p => A p.1)
    (rad := fun p => r p.1) (dirs := fun p => rotate p.2 (ξ p.1))
    (center := fun p => act p.2 (X p.1)) hb hl hK hc (copies_count hcount)
    (fun p hp => hr p.1 (copies_mem.mp hp))
    (fun p hp => ((rotate p.2).norm_map _).trans (hξ p.1 (copies_mem.mp hp)))
    (fun p hp => hamp p.1 (copies_mem.mp hp)) (hz x)

end CriticalNS.Pulse

end Shard_OrbitPulseFamily

section Shard_AdvectionMix

/-! Inner-ball, outer-region, and global products for active bands, keeping the separate derivative losses in R, d, and h. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Scale HarmonicMean
open scoped Real

variable {D R B C d h P Q M : ℝ} {n : ℕ} {v w z : Slice}

@[expose] def advVelocity (n : ℕ) := innerVelocityFactor jetLeading * (zeta n)⁻¹^3
@[expose] def advGradient (n : ℕ) := innerGradientFactor jetLeading * (zeta n)⁻¹^4

private theorem advVelocity_nonneg (n : ℕ) : 0 ≤ advVelocity n :=
  mul_nonneg (innerVelocityFactor_nonneg jetLeading_nonneg)
    (pow_nonneg (inv_nonneg.mpr (zeta_pos _).le) _)

private theorem advGradient_nonneg (n : ℕ) : 0 ≤ advGradient n :=
  mul_nonneg (innerGradientFactor_nonneg jetLeading_nonneg)
    (pow_nonneg (inv_nonneg.mpr (zeta_pos _).le) _)

abbrev advLocal (B R d : ℝ) := (√B)⁻¹ * bandMass B d / R
abbrev advDrift (B R d : ℝ) := √B * bandMass B d / R^2
abbrev advShort (B R d : ℝ) := advLocal B R d + advDrift B R d
abbrev advFar (B R d : ℝ) := advLocal B R d * (1+d⁻¹)
abbrev advLong (B R d : ℝ) := √B * R^2 * bandPeak B d

private theorem advLocal_nonneg (hb : 0 < B) (hr : 0 < R) (hd : 0 < d) : 0 ≤ advLocal B R d :=
  div_nonneg (mul_nonneg (by positivity) (bandMass_pos hb hd).le) hr.le

private theorem advDrift_nonneg (hb : 0 < B) (R : ℝ) (hd : 0 < d) : 0 ≤ advDrift B R d :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (bandMass_pos hb hd).le) (sq_nonneg _)

private theorem advShort_nonneg (hb : 0 < B) (hr : 0 < R) (hd : 0 < d) : 0 ≤ advShort B R d :=
  add_nonneg (advLocal_nonneg hb hr hd) (advDrift_nonneg hb _ hd)

private theorem advFar_nonneg (hb : 0 < B) (hr : 0 < R) (hd : 0 < d) : 0 ≤ advFar B R d :=
  mul_nonneg (advLocal_nonneg hb hr hd) (by positivity)

private theorem advLong_nonneg (hb : 0 < B) (R : ℝ) (hd : 0 < d) : 0 ≤ advLong B R d :=
  mul_nonneg (by positivity) (bandPeak_pos hb hd).le

private theorem AdvectionBase.inner_exact (V : AdvectionBase n D R B C v)
    (hR : 0 < R) (hr : R ≤ D/40)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z) (hw : SmoothSlice w)
    (he : w = leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    let I := mixInterior n D R
    mixMass D I v (w-z) ≤ innerOldCost C * advVelocity n * Q * advLocal B R d ∧
    mixSlope D I v (w-z) ≤
      innerOldCost C * advGradient n * Q * (advLocal B R d / R) +
      velocityGradientCost * advVelocity n * Q * advDrift B R d := by
  intro I
  have hD : 0 < D := by linarith
  have hZ := Z.mass
  have hM := Z.mass_nonneg hD
  have hp := leray_eq_self Z.mean Z.solenoidal
  have hv := advVelocity_nonneg n
  have hg := advGradient_nonneg n
  have hi (x : Torus) (hx : D * flatDist x 0 ≤ layer n R 8) :
      ‖(w-z) x‖ ≤ advVelocity n * (Q * bandMass B d / R^3) ∧
      ‖spatialGradient D (w-z) x‖ ≤ advGradient n * (Q * bandMass B d / R^3) / R := by
    rw [he,le_div_iff₀' hR]
    have h := innerComponents n hR hr Z.smooth hp hx
    have h' := div_le_div_of_nonneg_right hZ (by positivity : 0 ≤ R^3)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_left h' hv),
      h.2.trans (mul_le_mul_of_nonneg_left h' hg)⟩
  have h := mix_inner n hD hR V.smooth (hw.sub Z.smooth) V.inner V.slope
    (mul_nonneg hv (div_nonneg hM (by positivity)))
    (div_nonneg (mul_nonneg hg (div_nonneg hM (by positivity))) hR.le)
    (fun x hx => (hi x hx).1) (fun x hx => (hi x hx).2)
  refine ⟨h.1.trans_eq ?_,h.2.trans_eq ?_⟩
  · unfold advLocal
    field_simp
  · unfold advLocal advDrift
    field_simp

private theorem AdvectionBase.outer_exact (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 0 < R)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z) :
    let J := mixExterior n D R
    mixMass D J v z ≤ outerOldCost n C * Q * advLocal B R d ∧
    mixSlope D J v z ≤ outerOldCost n C * Q * (advLocal B R d * (R⁻¹ + d⁻¹)) := by
  intro J
  have ho := outerOldCost_nonneg n C
  have h₁ (x : Torus) (hx : layer n R 2 ≤ D * flatDist x 0) :
      ‖v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R :=
    (le_add_of_nonneg_right (mul_nonneg hR.le (norm_nonneg _))).trans (V.outer x hx)
  have h₂ (x : Torus) (hx : layer n R 2 ≤ D * flatDist x 0) :
      ‖spatialGradient D v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R / R :=
    (le_div_iff₀' hR).mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans (V.outer x hx))
  have h := mix_outer n hD R V.smooth Z.smooth Z.mass Z.gradientMass
    (by positivity) (by positivity) h₁ h₂
  exact ⟨h.1.trans_eq (by unfold advLocal; ring),h.2.trans_eq (by unfold advLocal; ring)⟩

private theorem AdvectionBase.large_exact (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 0 < R)
    (Z : LocalizedBounds D h (P * bandPeak B d) M z) :
    mixMass D univ v z ≤ localVelocityCost D R * P * advLong B R d ∧
    mixSlope D univ v z ≤
      (localVelocityCost D R / h + velocityGradientCost / R) * P * advLong B R d := by
  have h := mix_large hD V.smooth Z.smooth V.mass V.slope Z.value Z.gradient
  refine ⟨h.1.trans_eq ?_,h.2.trans_eq ?_⟩
  · unfold advLong
    ring
  · unfold advLong
    field_simp

end CriticalNS.Fourier

end Shard_AdvectionMix

section Shard_AdvectionDyadic

/-! Total price of the nonlinear commutator derived from bandwise estimates where the two effective ranges overlap. The cutoff X may be adjusted with the two-sided constants, while inner-ball and outer-region coefficients are kept separate. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped CriticalNS.Fourier
variable {b d D R I O G X : ℝ}

@[expose] def switchCost (b R I O G X d : ℝ) :=
  if d ≤ X then I * advShort b R d + O * advFar b R d else G * advLong b R d

@[expose] def switchSum (b R I O G X : ℝ) :=
  2 * ((I * (1/R + b/R^2) + 2*O/R) * X) + 8/7 * (G * (b⁻¹*R^2 / X^3))

private theorem switchCost_nonneg (hb : 0 < b) (hr : 0 < R) (hd : 0 < d)
    (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) (X : ℝ) :
    0 ≤ switchCost b R I O G X d := by
  unfold switchCost
  split
  · exact add_nonneg (mul_nonneg hi (advShort_nonneg hb hr hd)) (mul_nonneg ho (advFar_nonneg hb hr hd))
  exact mul_nonneg hg (advLong_nonneg hb R hd)

private theorem advection_far_exact (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    advFar b R d = d / R * (d * sigma d + sigma d) := by
  have hp := Real.sqrt_pos.mpr hb
  unfold advFar advLocal bandMass
  field_simp

private theorem advection_far_linear (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    advFar b R d ≤ 2*d/R := by
  rw [advection_far_exact hb hr hd, mul_div_assoc, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [sigma_le_one d,mul_sigma_le_one hd])
    (by positivity)

private theorem advection_short_linear (hb : 0 < b) (hr : 0 < R) (hd : 0 < d)
    (hi : 0 ≤ I) (ho : 0 ≤ O) :
    I * advShort b R d + O * advFar b R d ≤
      (I * (1/R + b/R^2) + 2*O/R) * d := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (advection_mass_inner hb hr hd) hi)
    (mul_le_mul_of_nonneg_left (advection_far_linear hb hr hd) ho)).trans_eq ?_
  ring

private theorem switch_sum (hb : 0 < b) (hr : 0 < R) (hD : 0 < D)
    (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) (hx : 0 < X) (J : Finset ℕ) :
    (∑ i ∈ J, switchCost b R I O G X (wavelength D i)) ≤ switchSum b R I O G X := by
  let A := I * (1/R + b/R^2) + 2*O/R
  have ha : 0 ≤ A := by unfold A; positivity
  rw [← Finset.sum_filter_add_sum_filter_not J (fun i => wavelength D i ≤ X)]
  apply add_le_add
  · refine (Finset.sum_le_sum (g := fun i => A * wavelength D i) fun i h => ?_).trans ?_
    · rw [switchCost,ite_eq_left (Finset.mem_filter.mp h).2]
      exact advection_short_linear hb hr (wavelength_pos hD i) hi ho
    change _ ≤ 2 * (A * X)
    rw [show (2:ℝ) = 2/(2-1) by norm_num]
    exact sum_geometric_falling (by norm_num : (1:ℝ) < 2)
      (fun i => mul_nonneg ha (wavelength_pos hD i).le)
      (fun i => by rw [wavelength_succ]; ring) (mul_nonneg ha hx.le)
      (fun i h => mul_le_mul_of_nonneg_left (Finset.mem_filter.mp h).2 ha)
  · refine (Finset.sum_le_sum (g := fun i => G * (b⁻¹*R^2 / (wavelength D i)^3))
      fun i h => ?_).trans ?_
    · rw [switchCost,ite_eq_right (Finset.mem_filter.mp h).2,advLong,advection_large hb (wavelength_pos hD i)]
    rw [show (8/7:ℝ) = 8/(8-1) by norm_num]
    exact sum_geometric_rising (by norm_num : (1:ℝ) < 8)
      (fun i => by have := wavelength_pos hD i; positivity)
      (fun i => by have := wavelength_pos hD i; rw [wavelength_succ]; field_simp; ring)
      (by positivity)
      (fun i h => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ hx.le (le_of_not_ge (Finset.mem_filter.mp h).2) 3)) hg)


@[expose] def advSwitch (b R : ℝ) := R / (b*(R+b))^((1:ℝ)/4)

@[expose] def advFactor (b R I O G : ℝ) := 2 * (I + (2*O)*R/(R+b)) + 8/7 * G

@[expose] def advCost (b R I O G : ℝ) :=
  advFactor b R I O G * ((R+b)^((3:ℝ)/4) / (R*b^((1:ℝ)/4)))

private theorem switch_balanced (hb : 0 < b) (hr : 0 < R) (I O G : ℝ) :
    switchSum b R I O G (advSwitch b R) = advCost b R I O G := by
  obtain ⟨_,hp,hq,_⟩ := balance_crossing hb hr (d := 1) zero_lt_one
  have hf : I * (1 / R + b / R^2) + 2*O/R =
      (I + 2*O*R/(R+b)) * (1/R + b/R^2) := by
    have := add_pos hr hb
    field_simp
  dsimp only at hp hq
  unfold switchSum advSwitch advCost advFactor
  rw [hf, mul_assoc (I + _), ← hp, hq]
  ring

theorem advFactor_nonneg (hb : 0 < b) (hr : 0 < R) (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) :
    0 ≤ advFactor b R I O G := by unfold advFactor; positivity

private theorem advFactor_upper (hb : 0 < b) (hr : 0 < R) (ho : 0 ≤ O) (I G : ℝ) :
    advFactor b R I O G ≤ 2 * (I + 2*O) + 8/7 * G := by
  have h : 2*O*R/(R+b) ≤ 2*O := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (add_pos hr hb)).mpr (by linarith))
  unfold advFactor
  linarith

theorem advCost_active {κ : ℝ} (hb : 0 < b) (hk : 0 < κ) (hr : κ*b ≤ R)
    (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) :
    advCost b R I O G ≤ (2*(I + 2*O) + 8/7 * G) *
      (((κ+1)^((3:ℝ)/4) / κ) * (√b)⁻¹) := by
  have hr' := (mul_pos hk hb).trans_le hr
  exact mul_le_mul (advFactor_upper hb hr' ho I G) (active_crossing_bound hb hk hr)
    (by positivity) (by positivity)

private theorem switch_bands {ℓ : ℝ} (hb : 0 < b) (hr : 0 < R) (hD : 0 < D)
    (hi : 0 ≤ I) (ho : 0 ≤ O) (hg : 0 ≤ G) :
    (∑ w : Bands D ℓ, switchCost b R I O G (advSwitch b R) (wavelength D w)) ≤
      advCost b R I O G := by
  have hx : 0 < advSwitch b R := by unfold advSwitch; positivity
  rw [Finset.sum_coe_sort (retained D ℓ)
    (fun i => switchCost b R I O G (advSwitch b R) (wavelength D i)),
    ← switch_balanced hb hr]
  exact switch_sum hb hr hD hi ho hg hx _


end CriticalNS.Scale

end Shard_AdvectionDyadic

section Shard_AdvectionEnergyCost

/-! Two independent prices for the energy error, neither incurring the dual cost of the residual norms. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

@[expose] def energyShortCost (n : ℕ) (C Q Q' : ℝ) :=
  innerOldCost C * advVelocity n * Q + (Q'+Q) * outerOldCost n C

@[expose] def energyLongCost (D R P P' : ℝ) := localVelocityCost D R * (P'+P)

theorem energyShortCost_nonneg (n : ℕ) (C : ℝ) {Q Q' : ℝ} (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') :
    0 ≤ energyShortCost n C Q Q' :=
  add_nonneg (mul_nonneg (mul_nonneg (innerOldCost_nonneg _) (advVelocity_nonneg _)) hQ)
    (mul_nonneg (add_nonneg hQ' hQ) (outerOldCost_nonneg _ _))

theorem energyLongCost_nonneg {D R P P' : ℝ} (hR : 0 < R) (hr : R ≤ D)
    (hP : 0 ≤ P) (hP' : 0 ≤ P') : 0 ≤ energyLongCost D R P P' :=
  mul_nonneg (localVelocityCost_nonneg hR hr) (add_nonneg hP' hP)

end CriticalNS.Fourier

end Shard_AdvectionEnergyCost

section Shard_AdvectionPair

/-! Band coefficients shared by the two residual norms. Only terms of matching scale are merged, preserving the distinct near- and far-field decays. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Scale HarmonicMean
open scoped Real

variable {D R B C d h P Q P' Q' M : ℝ} {n : ℕ} {v w z : Slice}

@[expose] def advInnerCost (n : ℕ) (C Q : ℝ) :=
  max (2 * (innerOldCost C * advVelocity n * Q))
    (max (innerOldCost C * advGradient n * Q) (velocityGradientCost * advVelocity n * Q))

@[expose] def advOuterCost (n : ℕ) (C Q Q' : ℝ) :=
  max (2 * (Q' + (2 + layerStressCost n 13 17) * Q) * outerOldCost n C)
    ((Q' + (2 + layerForceCost n 13 17) * Q +
      2 * (1 + layerForceCost n 13 17) * layerCutCost n 3 7 1 * Q) * outerOldCost n C)

@[expose] def advLargeCost (n : ℕ) (D R P P' : ℝ) :=
  max (2 * localVelocityCost D R * (P' + layerStressCost n 13 17 * P))
    ((localVelocityCost D R + velocityGradientCost) * (P' + layerForceCost n 13 17 * P))

theorem advInnerCost_nonneg (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) : 0 ≤ advInnerCost n C Q :=
  le_max_of_le_left (mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (innerOldCost_nonneg _) (advVelocity_nonneg n)) hQ))

theorem advOuterCost_nonneg (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') :
    0 ≤ advOuterCost n C Q Q' := by
  have hs := activeStress_pos n
  have ho := outerOldCost_nonneg n C
  unfold advOuterCost
  exact le_max_of_le_left (by positivity)

theorem advLargeCost_nonneg (n : ℕ) (hR : 0 < R) (hr : R ≤ D) (hP : 0 ≤ P) (hP' : 0 ≤ P') :
    0 ≤ advLargeCost n D R P P' := by
  have hs := activeStress_pos n
  have hv := localVelocityCost_nonneg hR hr
  unfold advLargeCost
  exact le_max_of_le_left (by positivity)

private theorem AdvectionBase.inner_pair (V : AdvectionBase n D R B C v)
    (hR : 1 ≤ R) (hr : R ≤ D/40) (hb : 0 < B) (hd : 0 < d) (hQ : 0 ≤ Q)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z) (hw : SmoothSlice w)
    (he : w = leray (unitLocal (div_pos (zero_lt_one.trans_le hR)
      (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    let I := mixInterior n D R
    2 * mixMass D I v (w-z) ≤ advInnerCost n C Q * advShort B R d ∧
    mixSlope D I v (w-z) ≤ advInnerCost n C Q * advShort B R d := by
  intro I
  have hR₀ := zero_lt_one.trans_le hR
  have hm := advLocal_nonneg hb hR₀ hd
  have hg := advDrift_nonneg hb R hd
  have hk := advInnerCost_nonneg n C hQ
  obtain ⟨h₁,h₂⟩ := V.inner_exact hR₀ hr Z hw he
  constructor
  · refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right hg) hm hk
  · refine h₂.trans ?_
    rw [advShort,mul_add]
    exact add_le_add
      (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (div_le_self hm hR)
        (div_nonneg hm hR₀.le) hk)
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hg)

private theorem AdvectionBase.outer_pair (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 1 ≤ R) (hb : 0 < B) (hd : 0 < d) (hQ : 0 ≤ Q)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z) :
    let J := mixExterior n D R
    mixMass D J v z ≤ outerOldCost n C * Q * advFar B R d ∧
    mixSlope D J v z ≤ outerOldCost n C * Q * advFar B R d := by
  intro J
  have hR₀ := zero_lt_one.trans_le hR
  have hm := advLocal_nonneg hb hR₀ hd
  have hk := mul_nonneg (outerOldCost_nonneg n C) hQ
  obtain ⟨h₁,h₂⟩ := V.outer_exact hD hR₀ Z
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hm (le_add_of_nonneg_right (inv_nonneg.mpr hd.le))) hk),
    h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_left (inv_le_one_of_one_le₀ hR) _) hm) hk)⟩

private theorem AdvectionBase.large_pair (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 1 ≤ R) (hr : R ≤ D) (hb : 0 < B) (hd : 0 < d)
    (hP : 0 ≤ P) (hh : 1 ≤ h) (Z : LocalizedBounds D h (P * bandPeak B d) M z) :
    mixMass D univ v z ≤ localVelocityCost D R * P * advLong B R d ∧
    mixSlope D univ v z ≤ (localVelocityCost D R + velocityGradientCost) * P * advLong B R d := by
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨h₁,h₂⟩ := V.large_exact hD hR₀ Z
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add
    (div_le_self (localVelocityCost_nonneg hR₀ hr) hh)
    (div_le_self velocityGradientCost_nonneg hR)) hP) (advLong_nonneg hb R hd))⟩

end CriticalNS.Fourier

end Shard_AdvectionPair

section Shard_EnergyDyadic

/-! Energy pairings use only the velocity without derivative loss, priced by the weighted geometric mean of the short- and long-band coefficients (both permitted to vanish). -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal

open Real Damped
private theorem energy_profile_bound {b R d I G : ℝ} (hb : 0 < b) (hr : 0 < R) (hd : 0 < d)
    (hi : 0 ≤ I) (hg : 0 ≤ G) :
    min (I * (d/R)) (G * (b⁻¹ * R^2 / d^3)) ≤
      (I^3 * G)^((1:ℝ)/4) * (b*R)^(-(1:ℝ)/4) := by
  set m := min (I * (d / R)) (G * (b⁻¹ * R ^ 2 / d ^ 3))
  have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
  have hm1 : m ≤ I * (d / R) := min_le_left _ _
  have hm2 : m ≤ G * (b⁻¹ * R ^ 2 / d ^ 3) := min_le_right _ _
  have hm3 := pow_le_pow_left₀ hm0 hm1 3
  have hm4 : m ^ 4 ≤ (I ^ 3 * G) * (b * R)⁻¹ := by
    rw [pow_succ]
    refine (mul_le_mul hm3 hm2 hm0 (by positivity)).trans_eq ?_
    field_simp
  have hh := Real.rpow_le_rpow (by positivity) hm4 (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast m 4, ← Real.rpow_mul hm0, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_neg_one (b*R), ← Real.rpow_mul (by positivity)] at hh
  norm_num at hh
  simpa only [neg_div] using hh

theorem energy_cost_scaled {b R κ m I G A Z : ℝ} {p q : ℕ}
    (hb : 0 < b) (hk : 0 < κ) (hr : κ*b ≤ R) (hm : 0 < m)
    (hi : 0 ≤ I) (hg : 0 ≤ G) (ha : 0 ≤ A) (hz : 0 ≤ Z)
    (hi' : I ≤ A*m^p) (hg' : G ≤ Z*m^q) :
    (I^3 * G)^((1:ℝ)/4) * (b*R)^(-(1:ℝ)/4) ≤
      (A^3 * Z / κ)^((1:ℝ)/4) * m^(((3:ℝ)*p+q)/4) * (√b)⁻¹ := by
  have h1 : I^3 * G ≤ (A * m^p)^3 * (Z * m^q) := by
    have hi3 : I^3 ≤ (A * m^p)^3 := pow_le_pow_left₀ hi hi' 3
    exact mul_le_mul hi3 hg' hg (by positivity)
  have h1' : (I^3 * G)^((1:ℝ)/4) ≤ ((A * m^p)^3 * (Z * m^q))^((1:ℝ)/4) :=
    rpow_le_rpow (by positivity) h1 (by norm_num)
  have h2 : b * (κ * b) ≤ b * R := mul_le_mul_of_nonneg_left hr hb.le
  have hbR : 0 ≤ b * R := le_trans (by positivity) h2
  have h2' : (b * R)^(-(1:ℝ)/4) ≤ (b * (κ * b))^(-(1:ℝ)/4) :=
    rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
  have hmul : (I^3 * G)^((1:ℝ)/4) * (b*R)^(-(1:ℝ)/4) ≤
      ((A * m^p)^3 * (Z * m^q))^((1:ℝ)/4) * (b * (κ * b))^(-(1:ℝ)/4) :=
    mul_le_mul h1' h2' (rpow_nonneg hbR _) (by positivity)
  refine hmul.trans_eq ?_
  have hAZ : (A * m^p)^3 * (Z * m^q) = (A^3 * Z) * m^(p * 3 + q) := by
    rw [pow_add, pow_mul]
    ring
  have hnum : ((A * m^p)^3 * (Z * m^q))^((1:ℝ)/4) =
      (A^3 * Z)^((1:ℝ)/4) * m^(((3:ℝ)*p+q)/4) := by
    rw [hAZ, mul_rpow (by positivity) (by positivity), ← rpow_natCast m, ← rpow_mul hm.le]
    congr 2
    push_cast
    ring
  have hden : (b * (κ * b))^(-(1:ℝ)/4) = (κ^((1:ℝ)/4))⁻¹ * (√b)⁻¹ := by
    have hb2 : b * (κ * b) = κ * b ^ (2 : ℕ) := by ring
    have hexp : -(1:ℝ)/4 = -((1:ℝ)/4) := by ring
    rw [hb2, hexp, rpow_neg (by positivity), mul_rpow hk.le (by positivity),
      ← rpow_natCast b, ← rpow_mul hb.le, mul_inv, sqrt_eq_rpow]
    norm_num
  rw [hnum, hden, div_rpow (by positivity) hk.le, div_eq_mul_inv]
  ring

@[expose] def pairPrice (b R I G : ℝ) := 22/7 * ((I^3 * G)^((1:ℝ)/4) * (b*R)^(-(1:ℝ)/4))

@[expose] def pairProfile (b R I G d : ℝ) := min (I * (d/R)) (G * (b⁻¹ * R^2 / d^3))

theorem sum_pairProfile {D ℓ b R I G : ℝ} (hb : 0 < b) (hr : 0 < R)
    (hD : 0 < D) (hi : 0 ≤ I) (hg : 0 ≤ G) :
    (∑ w : Bands D ℓ, pairProfile b R I G (wavelength D w)) ≤ pairPrice b R I G := by
  rw [Finset.sum_coe_sort (retained D ℓ) (fun i => pairProfile b R I G (wavelength D i)),
    pairPrice,show (22/7:ℝ) = 2/(2-1)+8/(8-1) by norm_num]
  refine sum_two_profiles _ (f := fun i => I * (wavelength D i/R))
    (g := fun i => G * (b⁻¹ * R^2 / (wavelength D i)^3)) ?_ ?_
    (fun i _ => ⟨min_le_left _ _,min_le_right _ _⟩)
    (fun i _ => energy_profile_bound hb hr (wavelength_pos hD i) hi hg)
  · intro J _ hJ
    exact sum_geometric_falling (by norm_num : (1:ℝ) < 2)
      (fun i => by have := wavelength_pos hD i; positivity)
      (fun i => by rw [wavelength_succ]; ring) (by positivity) hJ
  · intro J _ hJ
    exact sum_geometric_rising (by norm_num : (1:ℝ) < 8)
      (fun i => by have := wavelength_pos hD i; positivity)
      (fun i => by have := wavelength_pos hD i; rw [wavelength_succ]; field_simp; ring)
      (by positivity) hJ


end CriticalNS.Scale

end Shard_EnergyDyadic

section Shard_AdvectionBand

/-! Two advection commutator bounds for each active band, freely interchangeable on the overlap 1 ≤ d ≤ R. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Scale Rotations
open scoped Real ENNReal

variable {D R B C d P Q P' Q' : ℝ} {n : ℕ} {v w z : Slice}

private theorem AdvectionBase.band_short (V : AdvectionBase n D R B C v)
    (hR : 1 ≤ R) (hr : R ≤ D/40) (hb : 0 < B) (hd : 0 < d) (hdr : d ≤ R)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q')
    (Z : VelocityBounds D d B P Q z) (W : LocalizedBand D R B d P' Q' w)
    (hev : Equivariant v) (hez : Equivariant z)
    (he : w = leray (unitLocal (div_pos (zero_lt_one.trans_le hR)
      (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    let A := advectionCommutator n (zero_lt_one.trans_le hR) hr V.smooth Z.smooth W.smooth
    let E := advInnerCost n C Q * advShort B R d + advOuterCost n C Q Q' * advFar B R d
    forceNorm A ≤ ENNReal.ofReal E ∧ stressNorm D A ≤ ENNReal.ofReal E := by
  intro A E
  have hD : 0 < D := by linarith
  have hR₀ := zero_lt_one.trans_le hR
  have Z' := band_unprojected hD hd hb hP hQ Z
  have W' := band_localized_small W hd hdr hQ'
  obtain ⟨hi,hi'⟩ := V.inner_pair hR hr hb hd hQ Z' W.smooth he
  obtain ⟨ha,ha'⟩ := V.outer_pair hD hR hb hd hQ Z'
  obtain ⟨hb₀,hb'⟩ := V.outer_pair hD hR hb hd hQ' W'
  have hf := activeForce_pos n
  have hs := activeStress_pos n
  have hc := layerCutCost_nonneg n (by norm_num : (3:ℝ) < 7) 1
  have hcl := div_le_self hc hR
  have hfar := advFar_nonneg hb hR₀ hd
  have ho := outerOldCost_nonneg n C
  constructor
  · refine (advection_small_force n hR₀ hr V.smooth Z.smooth W.smooth V.div
      Z.solenoidal W.solenoidal).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ advInnerCost n C Q * advShort B R d + outerOldCost n C * Q' * advFar B R d +
          (2 + layerForceCost n 13 17) * (outerOldCost n C * Q * advFar B R d) +
          2 * (1 + layerForceCost n 13 17) * layerCutCost n 3 7 1 *
            (outerOldCost n C * Q * advFar B R d) := by
        have hmass := mixMass_nonneg D (mixExterior n D R) v z
        gcongr
      _ ≤ E := by
        refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (le_max_right _ _) hfar))
        exact le_of_eq (by ring)
  · refine (advection_small_stress n hR₀ hr V.smooth Z.smooth W.smooth hev hez).trans
      (ENNReal.ofReal_le_ofReal (add_le_add hi ?_))
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add hb₀ (mul_le_mul_of_nonneg_left ha (by positivity))) (by norm_num)) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_left _ _) hfar)

private theorem AdvectionBase.band_long (V : AdvectionBase n D R B C v)
    (hh : 1 ≤ min d R) (hr : R ≤ D/40) (hb : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hP' : 0 ≤ P')
    (Z : VelocityBounds D d B P Q z) (W : LocalizedBand D R B d P' Q' w)
    (hev : Equivariant v) (hez : Equivariant z) :
    let A := advectionCommutator n (zero_lt_one.trans_le (le_min_iff.mp hh).2)
      hr V.smooth Z.smooth W.smooth
    let E := advLargeCost n D R P P' * advLong B R d
    forceNorm A ≤ ENNReal.ofReal E ∧ stressNorm D A ≤ ENNReal.ofReal E := by
  intro A E
  obtain ⟨hd,hR⟩ := le_min_iff.mp hh
  have hd₀ := zero_lt_one.trans_le hd
  have hR₀ := zero_lt_one.trans_le hR
  have hD : 0 < D := by linarith
  have hRD : R ≤ D := by linarith
  have Z' := band_unprojected hD hd₀ hb hP hQ Z
  obtain ⟨ha,ha'⟩ := V.large_pair hD hR hRD hb hd₀ hP hd Z'
  obtain ⟨hb₀,hb'⟩ := V.large_pair hD hR hRD hb hd₀ hP' hh W
  have hf := activeForce_pos n
  have hs := activeStress_pos n
  have hl := advLong_nonneg hb R hd₀
  constructor
  · refine (advection_large_force n hR₀ hr V.smooth Z.smooth W.smooth V.div
      Z.solenoidal W.solenoidal).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans (add_le_add hb' (mul_le_mul_of_nonneg_left ha' hf.le)) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)
  · refine (advection_large_stress n hR₀ hr V.smooth Z.smooth W.smooth hev hez).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add hb₀ (mul_le_mul_of_nonneg_left ha hs.le)) (by norm_num)) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)

end CriticalNS.Fourier

end Shard_AdvectionBand

section Shard_AdvectionEnergy

/-! Energy errors bypass the residual dual operators. Keep the smaller single-term coefficient,
and provide a price compatible with both residual norms. -/
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Scale
open scoped Real RealInnerProductSpace

variable {D R B C d h P Q P' Q' M : ℝ} {n : ℕ} {v w z : Slice}

private theorem activeStress_ge_one (n : ℕ) : 1 ≤ layerStressCost n 13 17 := by
  have hb : 0 ≤ layerRatio n 17 := (by norm_num : (0:ℝ) ≤ 1/2).trans
    (layerRatio_mem n (by norm_num) (by norm_num)).1
  have hg := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17) 1
  have hh := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17) 2
  rw [layerStressCost,localStressCost]
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem AdvectionBase.energy_short_exact (V : AdvectionBase n D R B C v)
    (hR : 0 < R) (hr : R ≤ D/40)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z)
    (W : LocalizedBounds D h P' (Q' * bandMass B d) w)
    (he : w = leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    mixMass D univ v (w-z) ≤
      (innerOldCost C * advVelocity n * Q + (Q'+Q) * outerOldCost n C) * advLocal B R d := by
  have hD : 0 < D := by linarith
  have h₁ (x : Torus) (hx : layer n R 2 ≤ D * flatDist x 0) :
      ‖v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R :=
    (le_add_of_nonneg_right (mul_nonneg hR.le (norm_nonneg _))).trans (V.outer x hx)
  have h₂ (x : Torus) (hx : layer n R 2 ≤ D * flatDist x 0) :
      ‖spatialGradient D v x‖ ≤ outerOldCost n C * (√B)⁻¹ / R / R :=
    (le_div_iff₀' hR).mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans (V.outer x hx))
  have ho := outerOldCost_nonneg n C
  have hW := (mix_outer n hD R V.smooth W.smooth W.mass W.gradientMass
    (by positivity) (by positivity) h₁ h₂).1
  refine (mixMass_diff D V.smooth Z.smooth W.smooth (measurable_mixInterior n D R)
    (mix_cover n D hR)).trans ?_
  exact (add_le_add (V.inner_exact hR hr Z W.smooth he).1
    (add_le_add hW (V.outer_exact hD hR Z).1)).trans_eq (by unfold advLocal; ring)

theorem AdvectionBase.energy_long_exact (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 0 < R)
    (Z : LocalizedBounds D d (P * bandPeak B d) Q z)
    (W : LocalizedBounds D h (P' * bandPeak B d) Q' w) :
    mixMass D univ v (w-z) ≤ localVelocityCost D R * (P'+P) * advLong B R d :=
  (mixMass_sub_le D univ V.smooth W.smooth Z.smooth).trans
    ((add_le_add (V.large_exact hD hR W).1 (V.large_exact hD hR Z).1).trans_eq (by ring))

private theorem AdvectionBase.energy_short (V : AdvectionBase n D R B C v)
    (hR : 0 < R) (hr : R ≤ D/40) (hb : 0 < B) (hd : 0 < d)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q')
    (Z : VelocityBounds D d B P Q z) (W : LocalizedBand D R B d P' Q' w)
    (he : w = leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    2 * mixMass D univ v (w-z) ≤
      advInnerCost n C Q * advShort B R d + advOuterCost n C Q Q' * advFar B R d := by
  have hD : 0 < D := by linarith
  have Z' := band_unprojected hD hd hb hP hQ Z
  have W' := LocalizedBounds.mono W (lt_min hd hR) le_rfl
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hQ')
  have h := V.energy_short_exact hR hr Z' W' he
  have hl := advLocal_nonneg hb hR hd
  have hf : advLocal B R d ≤ advFar B R d :=
    le_mul_of_one_le_right hl (le_add_of_nonneg_right (inv_nonneg.mpr hd.le))
  have hs := activeStress_pos n
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc,mul_add,add_mul]
  refine add_le_add (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right
    (advDrift_nonneg hb R hd)) hl (advInnerCost_nonneg n C hQ)) ?_
  refine mul_le_mul (le_trans ?_ (le_max_left _ _)) hf hl (advOuterCost_nonneg n C hQ hQ')
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (le_mul_of_one_le_left hQ (by linarith)) _) (by norm_num))
    (outerOldCost_nonneg _ _)

private theorem AdvectionBase.energy_long (V : AdvectionBase n D R B C v)
    (hR : 0 < R) (hr : R ≤ D/40) (hb : 0 < B) (hd : 0 < d)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (Z : VelocityBounds D d B P Q z) (W : LocalizedBand D R B d P' Q' w) :
    2 * mixMass D univ v (w-z) ≤ advLargeCost n D R P P' * advLong B R d := by
  have hD : 0 < D := by linarith
  have h := V.energy_long_exact hD hR (band_unprojected hD hd hb hP hQ Z) W
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc,← mul_assoc (2 : ℝ) (localVelocityCost D R)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) (advLong_nonneg hb R hd)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (le_mul_of_one_le_left hP (activeStress_ge_one n)) _)
    (mul_nonneg (by norm_num) (localVelocityCost_nonneg hR (by linarith)))

theorem locen {ι : Type*} [Fintype ι] (D : ℝ) (hv : SmoothSlice v)
    {Z W : ι → Slice} (hz : ∀ i, SmoothSlice (Z i)) (hw : ∀ i, SmoothSlice (W i)) :
    |∫ x, ⟪v x, (∑ i, W i) x⟫ ∂boxVolume D⁻¹| ≤
      |∫ x, ⟪v x, (∑ i, Z i) x⟫ ∂boxVolume D⁻¹| +
        ∑ i, mixMass D univ v (W i - Z i) := by
  have hi {F : ι → Slice} (h : ∀ i, SmoothSlice (F i)) (i : ι) :
      Integrable (fun x => ⟪v x, F i x⟫) (boxVolume D⁻¹) :=
    (hv.continuous.inner (𝕜 := ℝ) (h i).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he {F : ι → Slice} (h : ∀ i, SmoothSlice (F i)) :
      (∫ x, ⟪v x, (∑ i, F i) x⟫ ∂boxVolume D⁻¹) =
        ∑ i, ∫ x, ⟪v x, F i x⟫ ∂boxVolume D⁻¹ := by
    simp only [Finset.sum_apply,inner_sum]
    exact integral_finsetSum _ (fun i _ => hi h i)
  rw [he hw,he hz]
  have ht {x y e : ℝ} (h : |x-y| ≤ e) : |x| ≤ |y| + e := by
    have ha := abs_add_le y (x-y)
    rw [add_sub_cancel] at ha
    exact ha.trans (add_le_add_right h _)
  apply ht
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← integral_sub (hi hw i) (hi hz i),mixMass,Measure.restrict_univ,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_mixValue D hv ((hw i).sub (hz i)))
    (ae_of_all _ fun x => ?_)
  rw [← inner_sub_right]
  exact norm_inner_le_norm _ _

end CriticalNS.Fourier

end Shard_AdvectionEnergy

section Shard_AdvectionSum

/-! The advection commutator uses a common cutoff to control both dual norms, summing over wavelengths first before substituting the active radius. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate


open Scale Damped Radial
open scoped ENNReal
variable {b d D R C P Q P' Q' ℓ : ℝ} {n : ℕ} {v z w : Slice}

private theorem AdvectionBase.band_switch (V : AdvectionBase n D R b C v)
    (hb : 1 ≤ b) (hR : 2*√b ≤ R) (hr₀ : 0 < R) (hr : R ≤ D/40) (hd : 0 < d)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hp' : 0 ≤ P') (hq' : 0 ≤ Q')
    (Z : VelocityBounds D d b P Q z) (W : LocalizedBand D R b d P' Q' w)
    (hev : Equivariant v) (hez : Equivariant z)
    (he : w = leray (unitLocal (div_pos hr₀ (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    let A := advectionCommutator n hr₀ hr V.smooth Z.smooth W.smooth
    let E := switchCost b R (advInnerCost n C Q) (advOuterCost n C Q Q')
      (advLargeCost n D R P P') (advSwitch b R) d
    forceNorm A ≤ ENNReal.ofReal E ∧ stressNorm D A ≤ ENNReal.ofReal E := by
  have hb₀ := zero_lt_one.trans_le hb
  have ⟨h₁,h₂,_⟩ := crossing_in_window hb hR
  have hR₁ := h₁.trans h₂
  dsimp only [switchCost]
  split
  next h => exact V.band_short hR₁ hr hb₀ hd (h.trans h₂) hp hq hq' Z W hev hez he
  next h => exact V.band_long (le_min (h₁.trans (le_of_not_ge h)) hR₁) hr hb₀ hp hq hp' Z W hev hez

theorem AdvectionBase.sum (V : AdvectionBase n D R b C v)
    (hb : 1 ≤ b) (hx : 2*√b ≤ R) (hR : 0 < R) (hr : R ≤ D/40)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hp' : 0 ≤ P') (hq' : 0 ≤ Q')
    {Z W : Bands D ℓ → Slice}
    (hz : ∀ w : Bands D ℓ, VelocityBounds D (wavelength D w) b P Q (Z w))
    (hw : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P' Q' (W w))
    (hev : Equivariant v) (hez : ∀ w, Equivariant (Z w))
    (he : ∀ w, W w = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) (Z w))) :
    let A := ∑ w, advectionCommutator n hR hr V.smooth (hz w).smooth (hw w).smooth
    let E := advCost b R (advInnerCost n C Q) (advOuterCost n C Q Q')
      (advLargeCost n D R P P')
    forceNorm A ≤ ENNReal.ofReal E ∧ stressNorm D A ≤ ENNReal.ofReal E := by
  have hD : 0 < D := by linarith
  have hb₀ := zero_lt_one.trans_le hb
  have hi := advInnerCost_nonneg n C hq
  have ho := advOuterCost_nonneg n C hq hq'
  have hg := advLargeCost_nonneg n hR (by linarith : R ≤ D) hp hp'
  have hcost := switch_bands (ℓ := ℓ) hb₀ hR hD hi ho hg
  have hn (w : Bands D ℓ) := switchCost_nonneg hb₀ hR (wavelength_pos hD w) hi ho hg (advSwitch b R)
  have ht (w : Bands D ℓ) := V.band_switch hb hx hR hr (wavelength_pos hD w)
    hp hq hp' hq' (hz w) (hw w) hev (hez w) (he w)
  exact ⟨dualSize_sum_bound (fun i _ => hn i) (fun i _ => (ht i).1) hcost,
    dualSize_sum_bound (fun i _ => hn i) (fun i _ => (ht i).2) hcost⟩


end CriticalNS.Fourier

end Shard_AdvectionSum
