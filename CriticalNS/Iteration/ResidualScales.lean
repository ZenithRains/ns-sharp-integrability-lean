module

public import CriticalNS.Iteration.AdvectionPrices
public import CriticalNS.Iteration.DampedTime
public import CriticalNS.Iteration.DefectBudgets
public import CriticalNS.Iteration.GlobalTraces
public import CriticalNS.Iteration.GridViscosity
public import CriticalNS.Iteration.ProjectedPairs
public import CriticalNS.Iteration.WaveEquations
public import CriticalNS.Scales.Logarithmic
public import CriticalNS.Scales.Regimes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Filtered Source Prices, Corrected Damped Steps, and Slow Residual Budgets

Monograph chapter `CriticalNS.Iteration.ResidualScales` consolidating 11 topological layer sections.
-/

public section
noncomputable section

namespace CriticalNS.Scheme

/-!
## Grid Source Price

Force norms of point forces are summed termwise according to switching mass. Apply equivariance to complete orbits first, then apply filtering and localization to the sum.
-/

section

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

open Radial
variable {i : GridIndex J} {n : ℕ} {E : ℝ → ℝ} {a c : ℝ} {H : ℝ≥0}

open scoped ENNReal RealInnerProductSpace
variable {U : ℝ}

private theorem gridPointSource_force (hb : 0 < b) (hd : ∀ k, 0 < d k) {p : GridCopy J}
    (hi : p.1 ∈ selectedOrbits z) :
    forceNorm (projectForce (gridPointSource D Q d b m e G z t p)) ≤
      ENNReal.ofReal (switchWeight Q d b m e G z t p.1) := by
  refine (forceNorm_le_iff (switchWeight_nonneg hb hd hi)).mpr ?_
  intro φ hφ
  have hr := gridRadius_pos hb hd Q hi
  have hi' (x : Torus) : |⟪gridCopyDir z p, φ.val x⟫| ≤ 1 := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [gridCopyDir_norm, one_mul]
    exact hφ x
  rw [projectForce_apply, gridPointSource_apply, abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*π*gridRadius Q d b z p.1 ^ 3 by positivity)]
  refine (mul_le_mul_of_nonneg_left (hi' _) (by positivity)).trans ?_
  unfold switchWeight impulseMass
  exact le_of_eq (by ring)

private theorem grid_source_force (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) (hU : 0 ≤ U)
    (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (t : ℝ) :
    forceNorm (impulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t) ≤
      ENNReal.ofReal (switchBudget U) := by
  rw [impulseSum_copies hD hb hd, ← Finset.sum_attach]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (switchWeight_total hb hd hU hL t))
  exact dualSize_copies (T := forceTest)
    (fun i hi => switchWeight_nonneg hb hd (mem_openOrbits.mp hi).1)
    (fun p => gridPointSource_force hb hd (mem_openOrbits.mp (copies_mem.mp p.property)).1)

private theorem grid_source_equivariant :
    EquivariantResidual (impulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t) :=
  impulseSum_equivariant (fun _ g => rawCell_equivariant _ _ _ g)

variable [CriticalNS.Scale.Exponents]

@[expose] def filteredForce (n : ℕ) (A P M : ℝ) :=
  layerForceCost n 13 17 * ((1+lowMass)*A + lowMass*P) +
    (1+layerForceCost n 13 17) * ((1+lowMass)*M)

@[expose] def filteredStress (n : ℕ) (A P M : ℝ) :=
  layerStressCost n 13 17 * (lowMoment*A + lowMass*P) +
    (1+layerStressCost n 13 17) * (lowMoment*M)

variable {F F₀ μ : ℝ → Residual} {q ℓ A P M : ℝ}

private theorem LocalSource.filter_price (h : LocalSource n E c b a D A F)
    (ha : 0 < a) (hq : 0 < q) (hsmall : 5*q ≤ 2) (hD : 0 < D) (hℓ : 0 < ℓ)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (he : ∀ᵐ t, EquivariantResidual (F₀ t))
    (hf : ∀ᵐ t, forceNorm (F t - F₀ t) ≤ ENNReal.ofReal P)
    (hs : ∀ᵐ t, stressNorm D (F t - F₀ t) ≤ ENNReal.ofReal (P*ℓ))
    (heμ : ∀ t, EquivariantResidual (μ t))
    (hm : ∀ t, forceNorm (μ t) ≤ ENNReal.ofReal M) :
    ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a q t)
      (hr : extendedRadius E c b a q t ≤ D/40),
      let C := gatedLayer n hR hr (gateTime E b a q t)
      let h' := div_pos hℓ hD
      C (μ t) = μ t →
      DualPrice D (F t - C (lowResidual h' (F₀ t)) +
        (lowResidual h' (μ t) - C (lowResidual h' (μ t))))
        (filteredForce n A P M) (filteredStress n A P M * ℓ) := by
  filter_upwards [h.fixed ha hq hsmall, h.force, h.equiv, he, hf, hs]
    with t hfix hforce heq he₀ hft hst
  intro hR hr C h' hμ
  have hold := DualPrice.prior_gated n hR hr h' hA (gateTime_abs E b a q t)
    heq he₀ (hfix hR hr) hforce ⟨hft,hst,hP,mul_nonneg hP hℓ.le⟩
  have hnew := DualPrice.impulse_gated n hR hr h' hM (gateTime_abs E b a q t)
    (heμ t) hμ (hm t)
  refine (hold.add hnew).mono le_rfl (le_of_eq ?_)
  unfold filteredStress
  field_simp

private theorem grid_filtered_price (h : LocalSource n E c b a D A F)
    (ha : 0 < a) (hb : 0 < b) (hsmall : 5*η b γ₁ ≤ 2) (hD : 0 < D) (hℓ : 0 < ℓ)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hU : 0 ≤ U)
    (he : ∀ᵐ t, EquivariantResidual (F₀ t))
    (hf : ∀ᵐ t, forceNorm (F t - F₀ t) ≤ ENNReal.ofReal P)
    (hs : ∀ᵐ t, stressNorm D (F t - F₀ t) ≤ ENNReal.ofReal (P*ℓ))
    (hd : ∀ k, 0 < d k)
    (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) (η b γ₁) e G j (kind (z j).1))) :
    ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a (η b γ₁) t)
      (hr : extendedRadius E c b a (η b γ₁) t ≤ D/40),
      let C := gatedLayer n hR hr (gateTime E b a (η b γ₁) t)
      let h' := div_pos hℓ hD
      let w := impulseSum (fun j : ↥J => rawCell D b Q (η b γ₁) d e G j) z t
      C w = w →
      DualPrice D (F t - C (lowResidual h' (F₀ t)) +
        (lowResidual h' w - C (lowResidual h' w)))
        (filteredForce n A P (switchBudget U)) (filteredStress n A P (switchBudget U) * ℓ) :=
  h.filter_price ha (η_pos hb _) hsmall hD hℓ hA hP (switchBudget_nonneg hU) he hf hs
    (fun _ => grid_source_equivariant) (grid_source_force hD hb hd hU hL)

end

/-!
## Grid Source Scale

Costs of prior sources and point forces, with truncation growths m² and m⁴, respectively. Retain cell errors and realized wavelengths first, then substitute the iteration budget.
-/

section

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse Scale Radial ChoiceSpace
open scoped ENNReal
variable {N n : ℕ} {A P M U ℓ D : ℝ}

@[expose] def filterBase (C K A P M : ℝ) := C * (K*A + lowMass*P) + (1+C) * (K*M)

private theorem filterBase_scale {C c K x : ℝ} (hx : 1 ≤ x) (hcx : c ≤ C*x)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    filterBase c K A P M ≤ filterBase C K A P M * x := by
  have hx' := zero_le_one.trans hx
  unfold filterBase
  calc
    _ ≤ C*x * (K*A + lowMass*P) + (x+C*x) * (K*M) := by gcongr
    _ = _ := by ring

private theorem filterBase_mono {C K : ℝ} (hc : 0 ≤ C) (hK : 0 ≤ K)
    (hA : A ≤ 1) (hP : P ≤ 1) (M : ℝ) :
    filterBase C K A P M ≤ filterBase C K 1 1 M := by
  unfold filterBase
  gcongr

private theorem filterBase_nonneg {C K : ℝ} (hc : 0 ≤ C) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    0 ≤ filterBase C K A P M := by
  unfold filterBase
  positivity

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

@[expose] def priorForceBase (A P M : ℝ) := filterBase activeForceBase (1+lowMass) A P M
@[expose] def priorStressBase (A P M : ℝ) := filterBase activeStressBase lowMoment A P M

private theorem filtered_scale (hN : 2 ≤ N) (n : ℕ) (hA : 0 ≤ A) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    filteredForce n A P M ≤ priorForceBase A P M * m N n ^ shellExp ∧
    filteredStress n A P M ≤ priorStressBase A P M * m N n ^ 4 := by
  have hm := adv_m_ge_one hN n
  exact ⟨filterBase_scale (Real.one_le_rpow hm shellExp_pos.le)
    (activeForce_scale_sharp hN n) (add_nonneg zero_le_one lowMass_pos.le) hA hP hM,
    filterBase_scale (one_le_pow₀ hm)
    (activeStress_scale hN n) lowMoment_pos.le hA hP hM⟩

@[expose] def switchForceBase (U : ℝ) := priorForceBase 1 1 (switchBudget U)
@[expose] def switchStressBase (U : ℝ) := 2 * priorStressBase 1 1 (switchBudget U)

private theorem switchForceBase_nonneg (hU : 0 ≤ U) : 0 ≤ switchForceBase U :=
  filterBase_nonneg activeForceBase_nonneg (add_nonneg zero_le_one lowMass_pos.le)
    zero_le_one zero_le_one (switchBudget_nonneg hU)

private theorem switchStressBase_nonneg (hU : 0 ≤ U) : 0 ≤ switchStressBase U :=
  mul_nonneg (by norm_num) (filterBase_nonneg activeStressBase_nonneg lowMoment_pos.le
    zero_le_one zero_le_one (switchBudget_nonneg hU))

private theorem eventual_filtered_grid (d : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ℓ < 2*η (pace.B N n) γ₂ →
      filteredForce n (pace.ρ N n) (pace.cellPrice d N n) (switchBudget U) ≤
        switchForceBase U * m N n ^ shellExp ∧
      filteredStress n (pace.ρ N n) (pace.cellPrice d N n) (switchBudget U) * ℓ ≤
        switchStressBase U * m N n ^ 4 * η (pace.B N n) γ₂ := by
  filter_upwards [eventually_ge_atTop 2, pace.eventually_cellPrice_small d zero_lt_one] with N hN hP
  intro n ℓ hℓ hr
  have hu := switchBudget_nonneg hU
  obtain ⟨hf,hs⟩ := filtered_scale hN n (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n) hu
  have h := m_nonneg N n
  have hK := add_nonneg zero_le_one lowMass_pos.le
  refine ⟨hf.trans (mul_le_mul_of_nonneg_right (filterBase_mono activeForceBase_nonneg hK
    (pace.ρ_le_one N n) (hP n).le _) (by positivity)), ?_⟩
  have hs' : priorStressBase (pace.ρ N n) (pace.cellPrice d N n) (switchBudget U) ≤
      priorStressBase 1 1 (switchBudget U) :=
    filterBase_mono activeStressBase_nonneg lowMoment_pos.le (pace.ρ_le_one N n) (hP n).le _
  have hb : 0 ≤ priorStressBase 1 1 (switchBudget U) :=
    filterBase_nonneg activeStressBase_nonneg lowMoment_pos.le zero_le_one zero_le_one hu
  refine (mul_le_mul (hs.trans (mul_le_mul_of_nonneg_right hs' (by positivity)))
    hr.le hℓ.le (by positivity)).trans (le_of_eq ?_)
  unfold switchStressBase
  ring

omit [CriticalNS.Scale.Exponents] in
private theorem eventual_price_restore {d g h C S : ℝ} (hd : 0 < d) (hgh : g < h)
    (hC : 0 ≤ C) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ F : Residual,
      DualPrice (1 / L d g N n) F (C * m N n ^ i) (S * m N n ^ j * η (B N n) h) →
      residualBudget (B N (n+1)) (δ d g N (n+1)) (B N n • F) ≤
        ENNReal.ofReal (ρ N (n+1)) := by
  filter_upwards [eventually_ge_atTop 2, absorb_ratios hgh (max C S) (↑(max i j))]
    with N hN hb
  intro n F hf
  have h₁ := adv_m_ge_one hN n
  have h₂ := m_nonneg N n
  have hp := hC.trans (le_max_left C S)
  have hη := η_pos (B_pos N n) h
  have hA : C * m N n ^ i ≤ max C S * m N n ^ (max i j) :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ h₁ (le_max_left i j))
      (by positivity) hp
  have hS : S * m N n ^ j ≤ max C S * m N n ^ (max i j) :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ h₁ (le_max_right i j))
      (by positivity) hp
  have hf' := hf.mono hA (mul_le_mul_of_nonneg_right hS hη.le)
  exact budget_next hd hf'.force_nonneg hf'.force hf'.stress
    (by simpa only [Real.rpow_natCast] using hb n)

private theorem filtered_and_local {R r g A' S' : ℝ} {v z w y : Slice}
    {F F' G T : Residual} (hR : 0 < R) (hr : R ≤ D/40) (h : 0 < r)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (hf : let C := gatedLayer n hR hr g
      DualPrice D (F - C (lowResidual h F') + (lowResidual h G - C (lowResidual h G))) A P)
    (hl : DualPrice D (localRemainder n hR hr g hv hz hw hy T) A' S') :
    DualPrice D (F + localResidual n hR hr h g hv hz hw hy F' G T + lowResidual h G)
      (A+A') (P+S') := by
  rw [localResidual_source]
  exact hf.add hl

end

/-!
## Pre-Pulse Momentum Equation

Here H is the realized momentum residual after localized correction. Both dual norms act on H plus low-pass ideal point forces,
while the remaining point forces are supplied by pulse modulation terms.
-/

section

variable [CriticalNS.Scale.Exponents]
open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale MeasureTheory Set Filter
open scoped Real NNReal

variable {D l b a c q α β r ν A₀ S₀ A₁ S₁ : ℝ} {n k : ℕ} {E : ℝ → ℝ}

@[expose] def CorrectedStep (D ν : ℝ) {r : ℝ} (hh : 0 < r) (v y U : Slice) (G : Residual)
    (A S : ℝ) : Prop :=
  SmoothSlice v ∧ SmoothSlice y ∧ SmoothSlice U ∧
    ∃ H : Residual, StepEquation D ν (v+y) U H ∧ DualPrice D (H + lowResidual hh G) A S

omit [CriticalNS.Scale.Exponents] in
theorem CorrectedStep.mono {v y U : Slice} {G : Residual} {hh : 0 < r}
    (h : CorrectedStep D ν hh v y U G A₀ S₀) (ha : A₀ ≤ A₁) (hs : S₀ ≤ S₁) :
    CorrectedStep D ν hh v y U G A₁ S₁ := by
  obtain ⟨hv,hy,hu,H,hH,hp⟩ := h
  exact ⟨hv,hy,hu,H,hH,hp.mono ha hs⟩

variable {W H : Velocity} {A F G : ℝ → Residual} {K : ℝ≥0} {ρ P Q J : ℝ}
  {U X Y : Bands (1/l) (wavelength (1/l) k) → Velocity}

private theorem LocatedInput.corrected_price (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hb : 1 ≤ b) (hl : 0 < l) (heq : b*l = a) (ha : 0 < a)
    (hq : 0 < q) (h₀ : 5*q ≤ 2) (hδ : a*q ≤ 1+supEnergy E)
    (hℓ : η b γ₂ ≤ wavelength (1/l) k)
    (hR : ∀ t, 1 ≤ extendedRadius E c b a q t)
    (hℓR : ∀ t, wavelength (1/l) k ≤ extendedRadius E c b a q t)
    (hx : ∀ t, 2 ≤ energyTime E b a t → 2*√b ≤ shellRadius E c b a t)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (z : TimeCorrection (one_div_pos.mpr hl) k b ρ P Q J α β
      (rescaledVelocity b l (projectVelocity W)) F G U X Y)
    (hX : ∀ i, BoundedPartialsOn (X i) α β) (hab : α ≤ β)
    (he : ∀ t ∈ Icc α β, ∀ i, Equivariant (physicalCurl (1/l) (U i t)))
    (heT : ∀ t, EquivariantResidual (z.residual t))
    (hf : ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a q t)
        (hr : extendedRadius E c b a q t ≤ (1/l)/40),
      let C := gatedLayer n hR hr (gateTime E b a q t)
      let hD := one_div_pos.mpr hl
      let hh := div_pos (wavelength_pos hD k) hD
      DualPrice (1/l)
        (rescaledResidual b l A t - C (lowResidual hh (F t)) +
          (lowResidual hh (G t) - C (lowResidual hh (G t)))) A₀ S₀) :
    let D := 1/l
    let v := rescaledVelocity b l (projectVelocity W)
    let v' := rescaledSlope b l (projectVelocity H)
    let m := moving_cut n hE hc hsmall (zero_lt_one.trans_le hb) ha hq hδ α β
    let Z := totalVelocity D U
    let T := totalVelocity D X
    let hD := one_div_pos.mpr hl
    let hh := div_pos (wavelength_pos hD k) hD
    ∀ᵐ t ∂volume.restrict (Icc α β),
      CorrectedStep D (√b)⁻¹ hh (v t) (m.projected Z t) (v' t + m.projectedSlope Z T t) (G t)
        (A₀ + remainderForce n k E c b a D q K ρ P Q J t)
        (S₀ + remainderStress n k E c b a D q K ρ P Q J t) := by
  intro D v v' m Z T hD hh
  have hL := h.localres g hE hK hc hsmall hb hl heq ha hq h₀ hδ hℓ hR hℓR hx
    hρ hP hQ hJ z hX hab he heT
  have hs := (h.trace.leray.rescale (zero_lt_one.trans_le hb) hl).slope
  filter_upwards [hL,ae_restrict_of_ae hf,ae_restrict_of_ae hs] with t ht hf₀ hs₀
  obtain ⟨hR₀,hr,hv,hz,hu,hu',hy,heq',_,hp,_⟩ := ht
  exact ⟨hv,hu,hs₀.add hu',_,heq',
    filtered_and_local hR₀ hr hh hv hz hu hy.smooth (hf₀ hR₀ hr) hp⟩

end

/-!
## Two Main Sources of the Realized Option

Recover temporal control of the energy gap from the prior-velocity equation, peak bound, and Laplacian mass,
and verify from this that full-orbit point forces are preserved under layer-13 tests as well as the mass of the time switch.
-/

section

variable [CriticalNS.Scale.Exponents]
open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale MeasureTheory Set Filter ChoiceSpace
open scoped Real NNReal ENNReal

variable {l b a c r C D ℓ P T : ℝ} {n k : ℕ} {E : ℝ → ℝ} {K : ℝ≥0}
  {W H : Velocity} {A F : ℝ → Residual}

theorem LocatedInput.gap_rate (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (hC : 0 ≤ C)
    (hη : η b γ₁ ≤ 1/16) (hr : 0 ≤ r) (hr' : r ≤ 1) (hE : Continuous E)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s-t|)
    (htop : ∀ t x, ‖projectVelocity W t x‖ ≤ C * (b^2/l)) (s t : ℝ) :
    |gapAt E (projectVelocity W) b a s - gapAt E (projectVelocity W) b a t| ≤
      (1/4+4*C) * |s-t| := by
  subst a
  have hv := h.trace.leray.rescale hb hl
  have hw := h.trace.rescale hb hl
  refine prior_gap_rate hb hl hC hη hr hr' he htop rfl hv.smooth ?_ ?_ hv.lip
    (fun _ => rescaledVelocity_laplace hb hl (h.trace.leray.smooth _) (g.laplace _))
    (h.source hb hl hE g).force (hv.grid_data (h.project_eqn hb hl g)) s t
  · rw [rescale_project h.trace.smooth]
    exact fun t => divergenceX_leray (hw.smooth t)
  rw [rescale_project h.trace.smooth]
  exact fun t => integral_leray (hw.smooth t)

variable {d : Fin (k+1) → ℝ} {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}

private theorem SupportedOptions.filtered_price {v : Velocity}
    (hz : SupportedOptions (energyAt E b a) z) (hA : LocalSource n E c b a D r A)
    (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D) (hℓ : 0 < ℓ)
    (hη : η b γ₁ ≤ 1/16) (hr : 0 ≤ r) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hw : windowRate K b a γ₁ < zeta n/20)
    (hd : ∀ i, 0 < d i) (hg : ∀ t, gap (E t) a (energy v t))
    (he₀ : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s-t|)
    (hg₀ : ∀ s t, |gapAt E v b a s - gapAt E v b a t| ≤ (1/4+4*C) * |s-t|)
    (hbase : ∀ j, D * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7)
    (hbudget : ∀ t, 2*η b γ₁ ≤ energyTime E b a t →
      travelBudget 2 ≤ 117/40 * (zeta n * shellRadius E c b a t))
    (heF : ∀ᵐ t, EquivariantResidual (F t))
    (hf : ∀ᵐ t, forceNorm (A t - F t) ≤ ENNReal.ofReal P)
    (hs : ∀ᵐ t, stressNorm D (A t - F t) ≤ ENNReal.ofReal (P*ℓ)) :
    let J := timeCells (T/spacing b a)
    let V := fun j : ↥J => rawCell D b 2 (η b γ₁) d (energyAt E b a) (gapAt E v b a) j
    let G := impulseSum V z
    let U := switchBudget (amplitudePrice C)
    ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a (η b γ₁) t)
      (hD' : extendedRadius E c b a (η b γ₁) t ≤ D/40),
      let L := gatedLayer n hR hD' (gateTime E b a (η b γ₁) t)
      let hh := div_pos hℓ hD
      DualPrice D (A t - L (lowResidual hh (F t)) +
        (lowResidual hh (G t) - L (lowResidual hh (G t))))
        (filteredForce n r P U) (filteredStress n r P U * ℓ) := by
  intro J V G U
  have h₁ := cellAmp_uniform hd hb ha hη hg he₀ hg₀ 2
  have h₂ := gridAmplitude_uniform hb ha hd hη hg he₀ hg₀ 2 z
  have h₃ := grid_filtered_price (z := z) hA ha hb (by linarith) hD hℓ hr hP
    (amplitudePrice_nonneg hC) heF hf hs hd (fun j => h₁ j (kind (z j).1))
  have he' (s t) := (he₀ s t).trans (mul_le_mul_of_nonneg_right (small_sqrt hη) (abs_nonneg _))
  filter_upwards [h₃] with t ht
  intro hR hD'
  exact ht hR hD' (grid_source_fixed he hK hc hb ha hD hw hd (fun s => (gapAt_mem ha hg s).2.1)
    (fun i => (h₂ i).continuous.continuousOn)
    (fun h => hz.low_amplitude hb ha hd hT hη he' hg h 2) hbase (hbudget t) hR hD')
private theorem LocatedInput.filtered_price (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hz : SupportedOptions (energyAt E b a) z)
    (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hl : 0 < l) (heq : b*l = a) (hℓ : 0 < ℓ)
    (hη : η b γ₁ ≤ 1/16) (hr : 0 ≤ r) (hr' : r ≤ 1) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hw : windowRate K b a γ₁ < zeta n/20) (hd : ∀ i, 0 < d i)
    (he₀ : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s-t|)
    (htop : ∀ t x, ‖projectVelocity W t x‖ ≤ C * (b^2/l))
    (hbase : ∀ j, (1/l) * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7)
    (hbudget : ∀ t, 2*η b γ₁ ≤ energyTime E b a t →
      travelBudget 2 ≤ 117/40 * (zeta n * shellRadius E c b a t))
    (heF : ∀ᵐ t, EquivariantResidual (F t))
    (hf : ∀ᵐ t, forceNorm (rescaledResidual b l A t - F t) ≤ ENNReal.ofReal P)
    (hs : ∀ᵐ t, stressNorm (1/l) (rescaledResidual b l A t - F t) ≤ ENNReal.ofReal (P*ℓ)) :
    let D := 1/l
    let J := timeCells (T/spacing b a)
    let V := fun j : ↥J => rawCell D b 2 (η b γ₁) d (energyAt E b a) (gapAt E (projectVelocity W) b a) j
    let G := impulseSum V z
    let U := switchBudget (amplitudePrice C)
    ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a (η b γ₁) t)
      (hD' : extendedRadius E c b a (η b γ₁) t ≤ D/40),
      let L := gatedLayer n hR hD' (gateTime E b a (η b γ₁) t)
      let hh := div_pos hℓ (one_div_pos.mpr hl)
      DualPrice D (rescaledResidual b l A t - L (lowResidual hh (F t)) +
        (lowResidual hh (G t) - L (lowResidual hh (G t))))
        (filteredForce n r P U) (filteredStress n r P U * ℓ) :=
  hz.filtered_price (h.source_eq hb hl heq hK.continuous g) he hK hT hc hb ha
    (one_div_pos.mpr hl) hℓ hη hr hP hC hw hd g.energy_gap he₀
    (h.gap_rate g hb hl heq hC hη hr hr' hK.continuous he₀ htop) hbase hbudget heF hf hs

end

/-!
## Realized Combination of the Two Main Sources and Local Remainders

Inputs are the amplitude control and cell errors produced by each step's construction.
Retain the separate exponents and prefactors of both remainders first, then substitute the one-step price target.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open Damped CriticalNS.Fourier Chart Scale Filter
open scoped Real

variable {E : ℝ → ℝ} {c K T C p κ ρ₀ θ η₀ ε : ℝ}

private theorem eventual_source_prices (hE : LipEnergy E) (hc : 0 < c) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4)
    (hρ : 0 < ρ₀) (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := wavelength D k
      let I := gridSelection pace T d γ₁ N n ℓ
      let U := amplitudePrice C
      let r := pace.ρ N n
      let P := pace.cellPrice d N n
      let A := 2*orbitBudget U
      let Z := r+P+rawBudget U
      let P₀ := potentialTop I A p hκ none Z
      let Q₀ := potentialOne b γ₂ A hκ Z
      let J := errorConstant Z 0 0 (longConstant b I A p hκ none ρ₀)
      η b γ₂ ≤ ℓ → ℓ < 2*η b γ₂ →
      filteredForce n r P (switchBudget U) + remainderForce n k E c b a D (η b γ₁) K ρ₀ P₀ Q₀ J t <
        switchForceBase U * m N n ^ shellExp + ε * b^(-θ) ∧
      filteredStress n r P (switchBudget U) * ℓ +
          remainderStress n k E c b a D (η b γ₁) K ρ₀ P₀ Q₀ J t <
        switchStressBase U * m N n ^ 4 * η b γ₂ + ε * b^(-η₀) := by
  let d := 1+supEnergy E
  have hu := amplitudePrice_nonneg hC
  filter_upwards [eventual_remainder_uncut (pace := pace) hE hc hK hT hu (by norm_num : (0:ℝ) ≤ 2)
      hp hκ₀ hκ hρ 0 0 hθ hη hε,
    pace.eventually_cellPrice_small d zero_lt_one,eventual_filtered_grid (pace := pace) d hu] with N h hP hf
  intro n k t _ b a D ℓ I U r P A Z P₀ Q₀ J hℓ hℓ'
  have h₀ : 0 ≤ r + P := add_nonneg (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n)
  have h₁ : r+P ≤ 2 := by linarith [show r ≤ 1 from pace.ρ_le_one N n,show P < 1 from hP n]
  obtain ⟨hf₀,hs₀⟩ := hf n ((η_pos (pace.B_pos N n) _).trans_le hℓ) hℓ'
  obtain ⟨hf₁,hs₁⟩ := h n k U (r+P) t hℓ hu h₀ (by simp [U]) (by simpa only [pow_zero,mul_one] using h₁)
  exact ⟨add_lt_add_of_le_of_lt hf₀ hf₁,add_lt_add_of_le_of_lt hs₀ hs₁⟩

private theorem eventual_step_prices (hE : LipEnergy E) (hc : 0 < c) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := wavelength D k
      let I := gridSelection pace T d γ₁ N n ℓ
      let U := amplitudePrice C
      let r := pace.ρ N n
      let P := pace.cellPrice d N n
      let A := 2*orbitBudget U
      let Z := r+P+rawBudget U
      let P₀ := potentialTop I A p hκ none Z
      let Q₀ := potentialOne b γ₂ A hκ Z
      let J := errorConstant Z 0 0 (longConstant b I A p hκ none ρ₀)
      η b γ₂ ≤ ℓ → ℓ < 2*η b γ₂ →
      filteredForce n r P (switchBudget U) + remainderForce n k E c b a D (η b γ₁) K ρ₀ P₀ Q₀ J t ≤
        (switchForceBase U + 1) * m N n ^ shellExp ∧
      filteredStress n r P (switchBudget U) * ℓ +
          remainderStress n k E c b a D (η b γ₁) K ρ₀ P₀ Q₀ J t ≤
        (switchStressBase U + 1) * m N n ^ 4 * η b γ₂ := by
  filter_upwards [eventual_source_prices (pace := pace) hE hc hK hT hC hp hκ₀ hκ hρ
    forceDecay_pos γ₂_lt_stressDecay zero_lt_one,
    eventually_ge_atTop (2:ℕ)] with N h hN
  intro n k t _ b a D ℓ I U r P A Z P₀ Q₀ J hℓ hℓ'
  have hx := adv_m_ge_one hN n
  obtain ⟨hf,hs⟩ := h n k t hℓ hℓ'
  refine ⟨hf.le.trans ?_,hs.le.trans ?_⟩
  · rw [add_mul,one_mul,neg_zero,Real.rpow_zero,one_mul]
    exact add_le_add le_rfl (Real.one_le_rpow hx shellExp_pos.le)
  rw [add_mul,add_mul,one_mul,one_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_left (η_pos (pace.B_pos N n) γ₂).le (one_le_pow₀ hx))

end

/-!
## Grid Residual Scale

Grid budget within the iteration. Realized logarithms are first bounded by a quartic polynomial, followed by the separate exponent margins of profile errors and cross terms.
-/

section

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill
open scoped Real Topology ENNReal

variable {N n : ℕ} {d g Q U M b a ℓ l A₀ A₁ S₀ S₁ : ℝ}

@[expose] def gridProfileLogBase (d g Q : ℝ) :=
  3 + |Real.log d| + |Real.log (gridRadiusLower Q)| + g

theorem gridProfileLogBase_pos (d Q : ℝ) (hg : 0 ≤ g) :
    0 < gridProfileLogBase d g Q := by unfold gridProfileLogBase; positivity

theorem gridProfileLog_scale (hd : 0 < d) (hg : 0 ≤ g) (hm : 1 ≤ m N n) (Q : ℝ) :
    gridProfileLog (L d g N n) (B N n) Q ≤ gridProfileLogBase d g Q * m N n ^ 4 := by
  have hb := B_pos N n
  have hl := L_pos hd g N n
  have hc := gridRadiusLower_pos Q
  have h1 := one_le_pow₀ hm (n := 4)
  have h3 : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ hm (by decide)
  have hp : P (m N n) - P N ≤ m N n ^ 4 :=
    (sub_le_self _ (sq_nonneg _)).trans (P_bound hm)
  have hlog := log_domain hd g N n
  rw [one_div,Real.log_inv] at hlog
  have hd' := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.log d))
  have hc' := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.log (gridRadiusLower Q)))
  rw [gridProfileLog,Real.log_div hb.ne' (mul_pos hl hc).ne',
    Real.log_mul hl.ne' hc.ne',show Real.log (B N n) = m N n ^ 3 from Real.log_exp _]
  unfold gridProfileLogBase
  rw [add_max]
  apply max_le
  · exact (add_zero _).trans_le ((le_mul_of_one_le_right
      (show (0:ℝ) ≤ 1 by norm_num) h1).trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Real.log d),abs_nonneg (Real.log (gridRadiusLower Q))]) (by positivity)))
  · linarith [neg_le_abs (Real.log d),neg_le_abs (Real.log (gridRadiusLower Q)),
      mul_le_mul_of_nonneg_left hp hg]

variable [CriticalNS.Scale.Exponents]

@[expose] def gridDefectBase (d Q : ℝ) :=
  defectPrice (10/CV) d (gridRadiusUpper Q) (gridProfileLogBase d γ₁ Q)

private theorem gridDefectBase_nonneg (hd : 0 < d) (Q : ℝ) :
    0 ≤ gridDefectBase d Q := by
  have hp := defectPeriodicCost_pos
  have hs := defectSmoothingCost_pos
  have hL := gridProfileLogBase_pos d Q γ₁_pos.le
  unfold gridDefectBase defectPrice
  positivity

private theorem gridDefect_scale (hd : 0 < d) (hm : 1 ≤ m N n) (hM : M ≤ 10) (Q : ℝ) :
    defectPrice (M/CV) (δ d γ₁ N n) (gridRadiusUpper Q)
      (gridProfileLog (L d γ₁ N n) (B N n) Q) ≤ gridDefectBase d Q * m N n ^ 4 := by
  have h₁ := one_le_pow₀ hm (n := 4)
  have hp := defectPeriodicCost_pos
  have hs := defectSmoothingCost_pos
  have hr := gridRadiusUpper_pos Q
  have hc := CV_pos
  have hδ := δ_pos hd γ₁ N n
  have hL := zero_lt_one.trans_le (gridProfileLog_ge (L d γ₁ N n) (B N n) Q)
  unfold gridDefectBase defectPrice
  rw [mul_assoc (10/CV),add_mul]
  refine mul_le_mul (div_le_div_of_nonneg_right hM hc.le) (add_le_add
    (le_mul_of_one_le_right hs.le h₁) ?_) (by positivity) (by positivity)
  rw [mul_assoc _ (gridProfileLogBase d γ₁ Q)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hδ hr).le (mul_le_mul_of_nonneg_right
      (δ_le_start hd γ₁_pos.le N n) hr.le) _) hp.le) (gridProfileLog_scale hd γ₁_pos.le hm Q)
    hL.le (by positivity)

private theorem eventual_grid_defect (hd : 0 < d) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M : ℝ, M ≤ 10 →
      let b := B N n
      let c := defectPrice (M/CV) (δ d γ₁ N n) (gridRadiusUpper Q)
        (gridProfileLog (L d γ₁ N n) b Q)
      c / gridRadiusLower Q * b ^ (-selfForceDecay) ≤ 1 ∧
      c * b ^ (-selfStressDecay) ≤ η b γ₂ := by
  have hc := gridDefectBase_nonneg hd Q
  have hr := gridRadiusLower_pos Q
  filter_upwards [eventually_ge_atTop 2,
    eventually_polynomial_decay Pace.cubic selfForceDecay_pos
      (div_nonneg hc hr.le) zero_lt_one 4,
    eventually_polynomial_decay Pace.cubic γ₂_lt_selfStressDecay hc zero_lt_one 4]
    with N hN h₀ h₁
  intro n M hM b c
  have hb := B_pos N n
  have h := gridDefect_scale hd (adv_m_ge_one hN n) hM Q
  constructor
  · refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hr.le)
      (Real.rpow_pos_of_pos hb _).le).trans ?_
    rw [mul_div_right_comm]
    simpa [Pace.B, Pace.slow] using (h₀ n).le
  · exact (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hb _).le).trans
      (by simpa [Pace.B, Pace.slow, η] using (h₁ n).le)

@[expose] def gridStepForce (Q U : ℝ) :=
  switchForceBase U + 1 + (1 + (1+lowMass)*switchBudget U + 48*gridLaplaceCost Q + 1)

@[expose] def gridStepStress (Q U : ℝ) :=
  switchStressBase U + 1 + (1 + 2*((5/2+lowMoment)*switchBudget U) + 48*gridGradientCost Q + 1)

private theorem gridStepForce_nonneg (Q : ℝ) (hU : 0 ≤ U) : 0 ≤ gridStepForce Q U := by
  have hv := gridLaplaceCost_pos Q
  have hw := switchBudget_nonneg hU
  have hs := switchForceBase_nonneg hU
  unfold gridStepForce
  positivity

private theorem gridStepStress_nonneg (Q : ℝ) (hU : 0 ≤ U) : 0 ≤ gridStepStress Q U := by
  have hv := gridGradientCost_pos Q
  have hw := switchBudget_nonneg hU
  have hs := switchStressBase_nonneg hU
  unfold gridStepStress
  positivity

private theorem gridForcePrice_scale {x : ℝ} (hx : 1 ≤ x) (hU : 0 ≤ U)
    (h₀ : A₀ ≤ (switchForceBase U+1)*x^shellExp) (h₁ : A₁ ≤ 1)
    (hd : defectPrice (M/CV) a (gridRadiusUpper Q) (gridProfileLog l b Q) /
      gridRadiusLower Q * b ^ (-selfForceDecay) ≤ 1) :
    gridForcePrice Q l b a M U A₀ A₁ ≤ gridStepForce Q U * x^shellExp := by
  have hm := lowMass_pos
  have hv := gridLaplaceCost_pos Q
  have hw := switchBudget_nonneg hU
  have h := le_mul_of_one_le_right
    (by positivity : 0 ≤ 1 + (1+lowMass)*switchBudget U + 48*gridLaplaceCost Q + 1)
    (Real.one_le_rpow hx shellExp_pos.le)
  unfold gridForcePrice gridStepForce
  linarith

private theorem gridStressPrice_scale {x : ℝ} (hx : 1 ≤ x) (hU : 0 ≤ U) (hb : 1 ≤ b)
    (hℓ : ℓ ≤ 2*η b γ₂)
    (h₀ : S₀ ≤ (switchStressBase U+1)*x^4*η b γ₂) (h₁ : S₁ ≤ η b γ₂)
    (hd : defectPrice (M/CV) a (gridRadiusUpper Q) (gridProfileLog l b Q) *
      b ^ (-selfStressDecay) ≤ η b γ₂) :
    gridStressPrice Q l b a M U ℓ S₀ S₁ ≤ gridStepStress Q U * x^4 * η b γ₂ := by
  have hm := lowMoment_pos
  have hv := gridGradientCost_pos Q
  have hw := switchBudget_nonneg hU
  have he := η_pos (zero_lt_one.trans_le hb) γ₂
  have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (by positivity : 0 ≤ 1 + 2*((5/2+lowMoment)*switchBudget U) + 48*gridGradientCost Q + 1)
    (one_le_pow₀ hx (n := 4))) he.le
  have hi : b⁻¹ ≤ η b γ₂ := by
    rw [← Real.rpow_neg_one b]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith [γ₂_lt_quarter])
  have hi' := mul_le_mul_of_nonneg_left hi hv.le
  have hℓ' := mul_le_mul_of_nonneg_left hℓ (by positivity : 0 ≤ (5/2+lowMoment)*switchBudget U)
  unfold gridStressPrice gridStepStress
  linarith

private theorem eventual_grid_residual_scale (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ,
      let b := B N n
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2*η b γ₂ →
      A₀ ≤ (switchForceBase U+1)*x^shellExp → S₀ ≤ (switchStressBase U+1)*x^4*η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      gridForcePrice Q l b a M U A₀ A₁ ≤ gridStepForce Q U*x^shellExp ∧
      gridStressPrice Q l b a M U ℓ S₀ S₁ ≤ gridStepStress Q U*x^4*η b γ₂ := by
  filter_upwards [eventually_ge_atTop 2,eventual_grid_defect hd Q] with N hN h
  intro n M ℓ A₀ S₀ A₁ S₁ b l a x hM hℓ hA₀ hS₀ hA₁ hS₁
  have hx := adv_m_ge_one hN n
  obtain ⟨hf,hs⟩ := h n M hM
  exact ⟨gridForcePrice_scale hx hU hA₀ hA₁ hf,
    gridStressPrice_scale hx hU (B_ge_one N n) hℓ hS₀ hS₁ hs⟩

theorem eventual_grid_price_restore (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ, ∀ F : Residual,
      let b := B N n
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2*η b γ₂ →
      A₀ ≤ (switchForceBase U+1)*x^shellExp → S₀ ≤ (switchStressBase U+1)*x^4*η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      DualPrice l⁻¹ F (gridForcePrice Q l b a M U A₀ A₁) (gridStressPrice Q l b a M U ℓ S₀ S₁) →
      residualBudget (B N (n+1)) (δ d γ₁ N (n+1)) (b • F) ≤ ENNReal.ofReal (ρ N (n+1)) := by
  filter_upwards [eventually_ge_atTop 2, eventual_grid_residual_scale hd Q hU,
    eventual_price_restore (S := gridStepStress Q U) hd γ₁_lt_γ₂ (gridStepForce_nonneg Q hU) 2 4]
    with N hN hs h
  intro n M ℓ A₀ S₀ A₁ S₁ F b l a x hM hℓ hA₀ hS₀ hA₁ hS₁ hF
  obtain ⟨hf,hσ⟩ := hs n M ℓ A₀ S₀ A₁ S₁ hM hℓ hA₀ hS₀ hA₁ hS₁
  have hx : x ^ shellExp ≤ x ^ (2 : ℕ) :=
    (Real.rpow_le_rpow_of_exponent_le (adv_m_ge_one hN n) shellExp_le_two).trans_eq
      (Real.rpow_natCast x 2)
  apply h n F
  rw [one_div]
  exact hF.mono (hf.trans (mul_le_mul_of_nonneg_left hx (gridStepForce_nonneg Q hU))) hσ

end

/-!
## Pre-Pulse Momentum Equation on the Realized Grid

Uses an arbitrary collection of orbits, correction potentials, and time representatives returned by simultaneous selection. Choosing a common starting point,
the conclusion holds for every step, every admissible final wavelength, and every integration interval containing all active windows.
-/

section

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale MeasureTheory Set Filter ChoiceSpace
open scoped Real NNReal ENNReal

variable {E : ℝ → ℝ} {K : ℝ≥0} {c T C p κ ρ₀ : ℝ}

private theorem corrected_step_nonneg {N n : ℕ} {d S : ℝ} (hC : 0 ≤ C)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) (hρ : 0 < ρ₀) :
    let b := pace.B N n; let U := amplitudePrice C
    let A₀ := 2 * orbitBudget U; let R₀ := pace.ρ N n + pace.cellPrice d N n + rawBudget U
    0 ≤ potentialTop S A₀ p hκ none R₀ ∧ 0 ≤ potentialOne b γ₂ A₀ hκ R₀ ∧
      0 ≤ errorConstant R₀ 0 0 (longConstant b S A₀ p hκ none ρ₀) := by
  have hU := amplitudePrice_nonneg hC
  have hm := add_nonneg (add_nonneg (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n))
    (rawBudget_nonneg hU)
  have hA := mul_nonneg zero_le_two (orbitBudget_nonneg hU)
  exact ⟨potentialTop_nonneg S hA hp hκ none hm,
    potentialOne_nonneg (pace.B_pos N n) γ₂ hA hκ₀ hκ hm,
    errorConstant_nonneg hm (le_refl 0)
      (longConstant_nonneg (pace.B_ge_one N n) hA hp hκ₀ hκ hρ S none) 0⟩

/-- Single-generation corrected-step specification at base index `N` and generation `n`:
given a located prior input, supported cell options, and a bandwise damped time correction,
produces the pre-pulse `CorrectedStep` with the sharp `m^{shellExp}` force and `m^4 η_2` stress
budgets almost everywhere on `[α, β]`. -/
abbrev CorrectedStepAt (E : ℝ → ℝ) (c T C p κ ρ₀ : ℝ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (hκ : κ < 1 / 4)
    (N n k j : ℕ) (d₀ α β : ℝ) : Prop :=
  let d := 1 + supEnergy E; let b := pace.B N n; let a := pace.δ d γ₁ N n
  let l := pace.L d γ₁ N n; let D := 1 / l
  let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
  let ℓ := wavelength D k; let hh := div_pos (wavelength_pos hD k) hD
  let I := timeCells (T / spacing b a); let S := selectionP I.card b D ℓ
  let U := amplitudePrice C; let r := pace.ρ N n; let P := pace.cellPrice d N n
  let A₀ := 2 * orbitBudget U; let R₀ := r + P + rawBudget U
  let P₀ := potentialTop S A₀ p hκ none R₀; let Q₀ := potentialOne b γ₂ A₀ hκ R₀
  let J := errorConstant R₀ 0 0 (longConstant b S A₀ p hκ none ρ₀)
  let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
  η b γ₂ ≤ ℓ → ℓ < 2 * η b γ₂ → 0 < d₀ → α ≤ β →
  ∀ {W H : Velocity} {A F : ℝ → Residual} {z : ↥I → OptionSpace (Fin (j + 1))},
    let v := rescaledVelocity b l (projectVelocity W)
    let v' := rescaledSlope b l (projectVelocity H); let F₀ := rescaledResidual b l A
    let e := energyAt E b a; let gap₀ := gapAt E (projectVelocity W) b a
    let μ := impulseSum (fun i : ↥I => rawCell D b 2 (η b γ₁) (gridBand d₀ j) e gap₀ i) z
    LocatedInput n E c a W H →
    PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A →
    (∀ t x, ‖projectVelocity W t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
    SupportedOptions e z →
    (∀ i, D * flatDist (anchor (z i).1) 0 ≤ layer n (shellRadius E c b a (midpoint b i)) 7) →
    (∀ᵐ t, EquivariantResidual (F t)) →
    (∀ᵐ t, forceNorm (F₀ t - F t) ≤ ENNReal.ofReal P) →
    (∀ᵐ t, stressNorm D (F₀ t - F t) ≤ ENNReal.ofReal (P * ℓ)) →
    ∀ {V X Y : Bands D ℓ → Velocity}
      (Z : TimeCorrection hD k b ρ₀ P₀ Q₀ J α β v F μ V X Y),
      (∀ i, BoundedPartialsOn (X i) α β) →
      (∀ t ∈ Icc α β, ∀ i, Equivariant (physicalCurl D (V i t))) →
      (∀ t, EquivariantResidual (Z.residual t)) →
      let u := totalVelocity D V; let u' := totalVelocity D X
      ∀ᵐ t ∂volume.restrict (Icc α β),
        CorrectedStep D (√b)⁻¹ hh (v t) (M.projected u t) (v' t + M.projectedSlope u u' t)
          (μ t) ((switchForceBase U + 1) * m N n ^ shellExp)
          ((switchStressBase U + 1) * m N n ^ 4 * η b γ₂)

private theorem corrected_step_at {N n k j : ℕ} {d₀ α β : ℝ}
    (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hC : 0 ≤ C) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) (hρ : 0 < ρ₀)
    (hpr : ∀ t : ℝ,
      let d := 1 + supEnergy E; let b := pace.B N n; let a := pace.δ d γ₁ N n
      let D := 1 / pace.L d γ₁ N n; let ℓ := wavelength D k
      let S := gridSelection pace T d γ₁ N n ℓ; let U := amplitudePrice C
      let r := pace.ρ N n; let P := pace.cellPrice d N n
      let A₀ := 2 * orbitBudget U; let R₀ := r + P + rawBudget U
      let P₀ := potentialTop S A₀ p hκ none R₀; let Q₀ := potentialOne b γ₂ A₀ hκ R₀
      let J := errorConstant R₀ 0 0 (longConstant b S A₀ p hκ none ρ₀)
      η b γ₂ ≤ ℓ → ℓ < 2 * η b γ₂ →
      filteredForce n r P (switchBudget U) + remainderForce n k E c b a D (η b γ₁) K ρ₀ P₀ Q₀ J t ≤
        (switchForceBase U + 1) * m N n ^ shellExp ∧
      filteredStress n r P (switchBudget U) * ℓ +
        remainderStress n k E c b a D (η b γ₁) K ρ₀ P₀ Q₀ J t ≤
        (switchStressBase U + 1) * m N n ^ 4 * η b γ₂)
    (hgeo : let d := 1 + supEnergy E; let b := pace.B N n; let a := pace.δ d γ₁ N n
      let q := η b γ₁; let R := extendedRadius E c b a q
      5 * q ≤ 2 ∧ a * q ≤ d ∧ (∀ t, 1 ≤ R t) ∧
        (∀ ℓ, ℓ ≤ 2 * η b γ₂ → ∀ t, ℓ ≤ R t) ∧
        (∀ t, 2 ≤ energyTime E b a t → 2 * √b ≤ shellRadius E c b a t))
    (hη : η (pace.B N n) γ₁ ≤ 1 / 16)
    (he : ∀ s t, |energyAt E (pace.B N n) (pace.δ (1 + supEnergy E) γ₁ N n) s -
        energyAt E (pace.B N n) (pace.δ (1 + supEnergy E) γ₁ N n) t| ≤
      √(η (pace.B N n) γ₁) * |s - t|)
    (hw : windowRate K (pace.B N n) (pace.δ (1 + supEnergy E) γ₁ N n) γ₁ < zeta n / 20 ∧
      ∀ t, 2 * η (pace.B N n) γ₁ ≤ energyTime E (pace.B N n) (pace.δ (1 + supEnergy E) γ₁ N n) t →
        travelBudget 2 ≤
          117 / 40 * (zeta n * shellRadius E c (pace.B N n) (pace.δ (1 + supEnergy E) γ₁ N n) t)) :
    CorrectedStepAt pace E c T C p κ ρ₀ hE hc hsmall hκ N n k j d₀ α β := by
  intro hℓ hℓ' hd₀ hab W H A F z v v' F₀ e gap₀ μ h g htop hz hbase heF hf hs V X Y Z hX heV heT u u'
  let ctx : Pace.StepContext pace (1 + supEnergy E) γ₁ γ₂ N n := ⟨start_pos hE⟩
  obtain ⟨hP₀, hQ₀, hJ⟩ := corrected_step_nonneg pace (N := N) (n := n) (d := 1 + supEnergy E)
    (S := selectionP (timeCells (T / spacing ctx.b ctx.a)).card ctx.b ctx.D (wavelength ctx.D k))
    hC hp hκ₀ hκ hρ
  obtain ⟨hq, hδ, hR, hℓR, hx⟩ := hgeo
  have hfilter := h.filtered_price g hz hE.nonneg hK hbound hc ctx.b_pos ctx.a_pos ctx.l_pos
    ctx.b_mul_l (wavelength_pos (one_div_pos.mpr ctx.l_pos) k) hη ctx.ρ_pos.le ctx.ρ_le_one
    (pace.cellPrice_nonneg _ N n) hC hw.1 (gridBand_pos hd₀ j) he htop hbase hw.2 heF hf hs
  have hres := h.corrected_price g hE hK hc hsmall ctx.b_ge_one ctx.l_pos ctx.b_mul_l ctx.a_pos
    ctx.q₁_pos hq hδ hℓ hR (hℓR _ hℓ'.le) hx hρ hP₀ hQ₀ hJ Z hX hab heV heT hfilter
  filter_upwards [hres] with t ht
  exact ht.mono (hpr t hℓ hℓ').1 (hpr t hℓ hℓ').2

theorem eventual_corrected_step (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hC : 0 ≤ C) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1 / 4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n k j : ℕ, ∀ d₀ α β : ℝ,
      CorrectedStepAt pace E c T C p κ ρ₀ hE hc hsmall hκ N n k j d₀ α β := by
  have hd := start_pos hE
  filter_upwards [eventual_step_prices (pace := pace) hE hc K.coe_nonneg hT hC hp hκ₀ hκ hρ,
    eventual_remainder_geometry (pace := pace) hE hc, pace.eventually_η_small γ₁_pos,
    pace.eventually_scaled_lip hK hd γ₁_pos.le (by linarith [γ₁_lt_one_seventh]),
    travelBudget_eventual (pace := pace) hE.nonneg K hc hd 2] with N hpr hgeo hη he hw
  intro n k j d₀ α β
  exact corrected_step_at pace hE hK hc hsmall hbound hC hp hκ₀ hκ hρ
    (fun t => hpr n k t) (hgeo n) (hη n) (he n) (hw n)

end

end CriticalNS.Scheme

namespace CriticalNS.Slow

/-!
## Residual Restoration Budget under Parametric Logarithmic Scales
-/

section

open Scale Filter Damped CriticalNS.Fourier CriticalNS.Scheme
open scoped Real ENNReal Topology

variable {N n : ℕ} {r K C i j k θ d g h S₀ X : ℝ}

private theorem laplace_factor (hK : 0 ≤ K) (hk : k < K) (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * B K N n ≤ B K N (n + 1) := by
  have ht : Tendsto (fun x : ℝ => C * x ^ (-(K - k))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hk)).const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_m
    (ht.eventually (gt_mem_nhds zero_lt_one))] with N hN hn
  intro n
  have hm := m_pos hN n
  rw [← div_le_one (B_pos hN _ _), mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (ratio_le hN hK n) (by positivity)).trans ?_
  rw [mul_assoc, ← Real.rpow_add hm, show k + -K = -(K - k) by ring]
  exact (hn n).le

theorem eventual_laplace_factor (Q : ℝ) (hX : 0 ≤ X) (j : ℕ) (hK : (j : ℝ) < K) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      (1 + X * m N n ^ j + 48 * gridLaplaceCost Q) * B K N n ≤ B K N (n + 1) := by
  have hc := gridLaplaceCost_pos Q
  have hp : 0 ≤ 1 + X + 48 * gridLaplaceCost Q := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ), laplace_factor
    ((Nat.cast_nonneg j).trans hK.le) hK hp] with N hN hn
  intro n
  have h := hn n
  rw [Real.rpow_natCast] at h
  have hx : 1 ≤ m N n ^ j := one_le_pow₀ (Tail.m_ge_one hN n)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (B_pos hN _ n).le) h
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hx)]

private theorem stress_factor (hr : 0 ≤ r) (hK : 0 < K) (hθ : 0 < θ) (hS : 0 ≤ S₀) (j : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, S₀ * m N n ^ j * B K N n ^ (-θ) ≤ ρ r N (n + 1) / 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), polynomial_rpow_lt hK hθ
    (show 0 ≤ 2 * (2 : ℝ) ^ r * S₀ by positivity) (j + r) zero_lt_one] with N hN ha
  intro n
  have hm := m_pos hN n
  have hb := B_pos hN K n
  have hmn := m_pos hN (n + 1)
  have hstep : m N (n + 1) ≤ 2 * m N n := by rw [m_succ]; linarith [Tail.m_ge_one hN n]
  have hp : m N (n + 1) ^ r ≤ (2 : ℝ) ^ r * m N n ^ r := by
    have h₁ := Real.rpow_le_rpow hmn.le hstep hr
    rwa [Real.mul_rpow (by norm_num) hm.le] at h₁
  have ht := (ha n K le_rfl).le
  rw [Real.rpow_add hm] at ht
  rw [ρ_eq_inv, ← one_div, div_right_comm, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hp (by positivity :
    0 ≤ S₀ * m N n ^ j * B K N n ^ (-θ))).trans
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact le_trans (le_of_eq (by ring)) ht

private theorem price_factors (hr : 0 ≤ r) (hK : 0 < K) (hi : i + r < K)
    (hθ : 0 < θ) (hC : 0 ≤ C) (hS : 0 ≤ S₀) (j : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C * m N n ^ i * (B K N n / B K N (n + 1)) +
        S₀ * m N n ^ j * B K N n ^ (-θ) ≤ ρ r N (n + 1) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    transition hr hK.le hi hθ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC),
    stress_factor hr hK hθ hS j] with N hN hf hs
  intro n
  have hm := m_pos hN n
  have hb := B_pos hN K n
  have ht := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Real.rpow_pos_of_pos hb (-θ)).le) (by positivity :
      0 ≤ 2 * C * m N n ^ i)).trans (hf n).2.1
  linarith only [ht, hs n]

private theorem budget_next (hN : 1 ≤ N) (hd : 0 < d) {F : Residual}
    (hf : DualPrice (1 / L d g K N n) F C (S₀ * η (B K N n) h))
    (hh : C * (B K N n / B K N (n + 1)) + S₀ * B K N n ^ (-(h - g)) ≤ ρ r N (n + 1)) :
    residualBudget (B K N (n + 1)) (δ d g K N (n + 1)) (B K N n • F) ≤
      ENNReal.ofReal (ρ r N (n + 1)) := by
  have hb := B_pos hN K n
  have hδ := δ_pos hd g K N n
  refine (budget_restored_le hb (L_pos hd hN g K n) (B_pos hN K (n + 1))
    (δ_pos hd g K N (n + 1)) hf.force_nonneg hf.stress_nonneg hf.force hf.stress).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [B_mul_L hN, δ_succ hN, η, mul_div_assoc C]
  rw [show -(h - g) = -h - -g by ring, Real.rpow_sub hb] at hh
  refine le_trans ?_ hh
  apply le_of_eq
  field_simp [hδ.ne']

private theorem eventual_price_restore (hr : 0 ≤ r) (hd : 0 < d) (hgh : g < h)
    (hC : 0 ≤ C) (hS : 0 ≤ S₀) {i j : ℝ} (hi₀ : 0 ≤ i) (hK : i + r < K) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ F : Residual,
      DualPrice (1 / L d g K N n) F (C * m N n ^ i) (S₀ * m N n ^ j * η (B K N n) h) →
      residualBudget (B K N (n + 1)) (δ d g K N (n + 1)) (B K N n • F) ≤
        ENNReal.ofReal (ρ r N (n + 1)) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), price_factors hr
    (lt_of_le_of_lt (add_nonneg hi₀ hr) hK) hK (sub_pos.mpr hgh) hC hS j]
    with N hN hp
  intro n F hf
  exact budget_next hN hd hf (hp n)

end

/-!
## Slow Grid

Compare amplitudes and region scales between the standard and slow paces, allowing direct reuse of the logarithmic losses from the original grid profiles.
-/

section

open Scale Filter Damped CriticalNS.Fourier CriticalNS.Scheme Pulse Hill
open scoped Real ENNReal Topology

variable {N n : ℕ} {d g K M U : ℝ}

private theorem B_le (hN : 1 ≤ N) (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    B K N n ≤ Scale.B N n := by
  apply (Real.log_le_log_iff (B_pos hN _ _) (Scale.B_pos _ _)).mp
  simpa only [Scale.B,Real.log_exp] using log_B_le hN hK hKN n

private theorem domain_le (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g)
    (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    1/L d g K N n ≤ 1/Scale.L d g N n :=
  (Real.log_le_log_iff (one_div_pos.mpr (L_pos hd hN _ _ _))
    (one_div_pos.mpr (Scale.L_pos hd _ _ _))).mp (log_domain_le hN hd hg hK hKN n)

private theorem L_ge (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g)
    (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    Scale.L d g N n ≤ L d g K N n := by
  have h := (div_le_div_iff₀ (L_pos hd hN _ _ _) (Scale.L_pos hd _ _ _)).mp
    (domain_le hN hd hg hK hKN n)
  simpa only [one_mul] using h

theorem δ_le_start (hd : 0 < d) (hg : 0 ≤ g) (hK : 0 ≤ K) (hN : 1 ≤ N) (n : ℕ) :
    δ d g K N n ≤ d :=
  mul_le_of_le_one_right hd.le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hg hK)) (S_nonneg hN n)))

theorem gridProfileLog_scale (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g)
    (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) (Q : ℝ) :
    gridProfileLog (L d g K N n) (B K N n) Q ≤ gridProfileLogBase d g Q * m N n^4 := by
  have hl := Scale.L_pos hd g N n
  have hb := B_pos hN K n
  have hc := gridRadiusLower_pos Q
  have ht := L_ge hN hd hg hK hKN n
  have hl' := hl.trans_le ht
  refine le_trans ?_ (CriticalNS.Scheme.gridProfileLog_scale hd hg (Tail.m_ge_one hN n) Q)
  exact add_le_add le_rfl (max_le_max le_rfl (Real.log_le_log (by positivity)
    ((div_le_div_of_nonneg_right (B_le hN hK hKN n) (mul_pos hl' hc).le).trans
      (div_le_div_of_nonneg_left (Scale.B_pos _ _).le (mul_pos hl hc)
        (mul_le_mul_of_nonneg_right ht hc.le)))))

theorem eventually_polynomial_decay {θ ε C p : ℝ} (hK : 0 < K) (hθ : θ < p)
    (hC : 0 ≤ C) (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ j * B K N n^(-p) < ε * B K N n^(-θ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),polynomial_rpow_lt hK (sub_pos.mpr hθ) hC (j : ℝ) hε] with N hN h
  intro n
  have hb := B_pos hN K n
  have hh := h n K le_rfl
  rw [Real.rpow_natCast] at hh
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hb (-θ)))
  rw [mul_assoc _ (B K N n ^ (-(p-θ))),← Real.rpow_add hb,show -(p-θ) + -θ = -p by ring]

variable [CriticalNS.Scale.Exponents]

private theorem gridDefect_scale (hd : 0 < d) (hK : 0 ≤ K) (hN : 1 ≤ N) (hKN : K ≤ N) (hM : M ≤ 10) (Q : ℝ) :
    defectPrice (M/CV) (δ d γ₁ K N n) (gridRadiusUpper Q)
      (gridProfileLog (L d γ₁ K N n) (B K N n) Q) ≤ gridDefectBase d Q * m N n ^ 4 := by
  have h₁ := one_le_pow₀ (Tail.m_ge_one hN n) (n := 4)
  have hp := defectPeriodicCost_pos
  have hs := defectSmoothingCost_pos
  have hr := gridRadiusUpper_pos Q
  have hc := CV_pos
  have hδ := δ_pos hd γ₁ K N n
  have hL := zero_lt_one.trans_le (gridProfileLog_ge (L d γ₁ K N n) (B K N n) Q)
  unfold gridDefectBase defectPrice
  rw [mul_assoc (10/CV),add_mul]
  refine mul_le_mul (div_le_div_of_nonneg_right hM hc.le) (add_le_add
    (le_mul_of_one_le_right hs.le h₁) ?_) (by positivity) (by positivity)
  rw [mul_assoc _ (gridProfileLogBase d γ₁ Q)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hδ hr).le (mul_le_mul_of_nonneg_right
      (δ_le_start hd γ₁_pos.le hK hN n) hr.le) _) hp.le) (gridProfileLog_scale hN hd γ₁_pos.le hK hKN n Q)
    hL.le (by positivity)

private theorem eventual_grid_defect (hK : 0 < K) (hd : 0 < d) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M : ℝ, M ≤ 10 →
      let b := B K N n
      let c := defectPrice (M/CV) (δ d γ₁ K N n) (gridRadiusUpper Q)
        (gridProfileLog (L d γ₁ K N n) b Q)
      c / gridRadiusLower Q * b ^ (-selfForceDecay) ≤ 1 ∧
      c * b ^ (-selfStressDecay) ≤ η b γ₂ := by
  have hc := gridDefectBase_nonneg hd Q
  have hr := gridRadiusLower_pos Q
  filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K),
    eventually_polynomial_decay hK selfForceDecay_pos
      (div_nonneg hc hr.le) zero_lt_one 4,
    eventually_polynomial_decay hK γ₂_lt_selfStressDecay hc zero_lt_one 4]
    with N hN hKN h₀ h₁
  intro n M hM b c
  have hb := B_pos hN K n
  have h := gridDefect_scale (n:=n) hd hK.le hN hKN hM Q
  constructor
  · refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hr.le)
      (Real.rpow_pos_of_pos hb _).le).trans ?_
    rw [mul_div_right_comm]
    simpa using (h₀ n).le
  · exact (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hb _).le).trans
      ((h₁ n).le.trans_eq (one_mul _))

private theorem eventual_grid_residual_scale (hK : 0 < K) (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ,
      let b := B K N n
      let l := L d γ₁ K N n
      let a := δ d γ₁ K N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2*η b γ₂ →
      A₀ ≤ (switchForceBase U+1)*x^shellExp → S₀ ≤ (switchStressBase U+1)*x^4*η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      gridForcePrice Q l b a M U A₀ A₁ ≤ gridStepForce Q U*x^shellExp ∧
      gridStressPrice Q l b a M U ℓ S₀ S₁ ≤ gridStepStress Q U*x^4*η b γ₂ := by
  filter_upwards [eventually_ge_atTop 2,eventual_grid_defect hK hd Q] with N hN h
  intro n M ℓ A₀ S₀ A₁ S₁ b l a x hM hℓ hA₀ hS₀ hA₁ hS₁
  have hx := adv_m_ge_one hN n
  obtain ⟨hf,hs⟩ := h n M hM
  exact ⟨gridForcePrice_scale hx hU hA₀ hA₁ hf,
    gridStressPrice_scale hx hU (B_ge_one (by omega) hK.le n) hℓ hS₀ hS₁ hs⟩

theorem eventual_grid_price_restore {r : ℝ} (hr : 0 ≤ r) (hK : r + shellExp < K)
    (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ, ∀ F : Residual,
      let b := B K N n
      let l := L d γ₁ K N n
      let a := δ d γ₁ K N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2*η b γ₂ →
      A₀ ≤ (switchForceBase U+1)*x^shellExp → S₀ ≤ (switchStressBase U+1)*x^4*η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      DualPrice l⁻¹ F (gridForcePrice Q l b a M U A₀ A₁) (gridStressPrice Q l b a M U ℓ S₀ S₁) →
      residualBudget (B K N (n+1)) (δ d γ₁ K N (n+1)) (b • F) ≤ ENNReal.ofReal (ρ r N (n+1)) := by
  filter_upwards [eventual_grid_residual_scale (by linarith [shellExp_pos] : 0 < K) hd Q hU,
    eventual_price_restore (K := K) (j := 4) hr hd γ₁_lt_γ₂ (gridStepForce_nonneg Q hU)
      (gridStepStress_nonneg Q hU) shellExp_pos.le (by linarith)]
    with N hs h
  intro n M ℓ A₀ S₀ A₁ S₁ F b l a x hM hℓ hA₀ hS₀ hA₁ hS₁ hF
  obtain ⟨hf,hσ⟩ := hs n M ℓ A₀ S₀ A₁ S₁ hM hℓ hA₀ hS₀ hA₁ hS₁
  apply h n F
  rw [one_div]
  simpa only [show (4 : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hF.mono hf hσ

end

end CriticalNS.Slow

namespace CriticalNS.Pace

/-!
## Rate Budget

Cross-step budget for both paces. The force margin for the slow pace is 28 − 20 − 2, and the margin for the realized Laplace step is 28 − 9.
-/

variable [CriticalNS.Scale.Exponents]
open Scale Filter
open scoped Real Topology

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Hill CriticalNS.Scheme
open scoped ENNReal
variable (pace : Pace) {N n : ℕ} {d g : ℝ} {U X : ℝ}

theorem gridProfileLog_scale (hd : 0 < d) (hg : 0 ≤ g) (hm : 1 ≤ m N n) (Q : ℝ) :
    gridProfileLog (pace.L d g N n) (pace.B N n) Q ≤ gridProfileLogBase d g Q * m N n ^ 4 := by
  by_cases hs : pace.slow N
  · simpa only [pace.L_slow hs, B, ite_eq_left hs] using
      Slow.gridProfileLog_scale (pace.slow_start hs) hd hg pace.K_pos.le (pace.slow_large hs) n Q
  · simpa only [pace.L_cubic hs, B, ite_eq_right hs] using Scheme.gridProfileLog_scale hd hg hm Q

theorem eventual_grid_price_restore (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ, ∀ F : Residual,
      let b := pace.B N n
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2 * η b γ₂ →
      A₀ ≤ (switchForceBase U + 1) * x ^ shellExp → S₀ ≤ (switchStressBase U + 1) * x ^ 4 * η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      DualPrice l⁻¹ F (gridForcePrice Q l b a M U A₀ A₁) (gridStressPrice Q l b a M U ℓ S₀ S₁) →
      residualBudget (pace.B N (n + 1)) (pace.δ d γ₁ N (n + 1)) (b • F) ≤
        ENNReal.ofReal (pace.ρ N (n + 1)) := by
  filter_upwards [Scheme.eventual_grid_price_restore hd Q hU,
    Slow.eventual_grid_price_restore pace.r_pos.le pace.K_gt hd Q hU] with N hc hl
  intro n
  by_cases hs : pace.slow N
  · simpa only [B, δ, pace.L_slow hs, ρ, ite_eq_left hs] using hl n
  · simpa only [B, δ, pace.L_cubic hs, ρ, ite_eq_right hs] using hc n

private theorem eventual_grid_residual_scale (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ,
      let b := pace.B N n
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2 * η b γ₂ →
      A₀ ≤ (switchForceBase U + 1) * x ^ shellExp → S₀ ≤ (switchStressBase U + 1) * x ^ 4 * η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      gridForcePrice Q l b a M U A₀ A₁ ≤ gridStepForce Q U * x ^ shellExp ∧
      gridStressPrice Q l b a M U ℓ S₀ S₁ ≤ gridStepStress Q U * x ^ 4 * η b γ₂ := by
  filter_upwards [Scheme.eventual_grid_residual_scale hd Q hU,
    Slow.eventual_grid_residual_scale pace.K_pos hd Q hU] with N hc hl
  intro n
  by_cases hs : pace.slow N
  · simpa only [B, δ, pace.L_slow hs, ite_eq_left hs] using hl n
  · simpa only [B, δ, pace.L_cubic hs, ite_eq_right hs] using hc n

theorem eventual_laplace_factor (Q : ℝ) (hX : 0 ≤ X) (j : ℕ) (hj : (j : ℝ) ≤ 13) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      (1 + X * m N n ^ j + 48 * gridLaplaceCost Q) * pace.B N n ≤ pace.B N (n + 1) := by
  filter_upwards [Scheme.eventual_laplace_factor Q hX j,
    Slow.eventual_laplace_factor Q hX j (lt_of_le_of_lt hj pace.K_gt_13)] with N hc hl
  intro n
  by_cases hs : pace.slow N
  · simpa only [B, ite_eq_left hs] using hl n
  · simpa only [B, ite_eq_right hs] using hc n

end CriticalNS.Pace

namespace CriticalNS.Scheme

/-!
## Grid Mix Scale

Prior-kernel budget for mixed stresses, using only the weighted sum of prior amplitudes times radii together with a uniform logarithmic upper bound.
-/

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill
open scoped Real Topology ENNReal

variable {N n : ℕ} {d Q F H Z R P C J J₀ T T₀ : ℝ}
  {κ : Type*} {I : Finset κ} {S J' : κ → ℝ}

private theorem priorPairCoefficient_le {A A' K K' : ℝ}
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hj : J ≤ J₀)
    (hA : 0 ≤ A) (ha : A ≤ A') (hK : 0 ≤ K) (hk : K ≤ K') :
    priorPairCoefficient A K P C J ≤ priorPairCoefficient A' K' P C J₀ := by
  have hp := hK.trans hk
  have ha' := hA.trans ha
  unfold priorPairCoefficient
  gcongr

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

omit [CriticalNS.Scale.Exponents] in
private theorem priorPairCoefficient_sum_le (hP : 0 ≤ P) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hj : J ≤ J₀) (hS : ∀ j ∈ I, 0 ≤ S j) (hs : ∑ j ∈ I, S j ≤ Z)
    (hK : ∀ j ∈ I, 0 ≤ J' j ∧ J' j ≤ J₀) :
    (∑ j ∈ I, priorPairCoefficient (S j) (J' j) P C J) ≤ priorPairCoefficient Z J₀ P C J₀ := by
  calc
    _ ≤ ∑ j ∈ I, priorPairCoefficient (S j) J₀ P C J₀ := Finset.sum_le_sum fun j h =>
      priorPairCoefficient_le hP hC hJ hj (hS j h) le_rfl (hK j h).1 (hK j h).2
    _ = priorPairCoefficient (∑ j ∈ I, S j) J₀ P C J₀ := by
      rw [priorPairCoefficient_sum I S (fun _ => J₀),← Finset.sum_mul]
      unfold priorPairCoefficient
      ring
    _ ≤ _ := priorPairCoefficient_le hP hC (hJ.trans hj) le_rfl (Finset.sum_nonneg hS)
      hs (hJ.trans hj) le_rfl

omit [CriticalNS.Scale.Exponents] in
private theorem mixCoefficient_le (C : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hj : J ≤ J₀) (ht : T ≤ T₀) :
    mixCoefficient 48 P C J T R ≤ mixCoefficient 48 P C J₀ T₀ R := by
  unfold mixCoefficient waveMassCost newPairCoefficient
  gcongr

@[expose] def fixedMix (P C J Z R : ℝ) :=
  mixCoefficient 48 P C J (priorPairCoefficient Z J P C J) R

omit [CriticalNS.Scale.Exponents] in
private theorem fixedMix_nonneg (hP : 0 ≤ P) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hZ : 0 ≤ Z) (hR : 0 ≤ R) : 0 ≤ fixedMix P C J Z R := by
  have ho := priorPairCoefficient_nonneg hP hC hJ hZ hJ
  unfold fixedMix mixCoefficient waveMassCost newPairCoefficient
  positivity

omit [CriticalNS.Scale.Exponents] in
private theorem fixedMix_scale {x : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hR : 0 ≤ R)
    (hx : 1 ≤ x) : fixedMix P C (J*x) Z R ≤ fixedMix P C J Z R * x := by
  have h := fixedMix_nonneg hP hC (le_refl (0:ℝ)) hZ hR
  refine (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) h)).trans_eq ?_
  unfold fixedMix mixCoefficient waveMassCost newPairCoefficient priorPairCoefficient
  ring

@[expose] def gridMixBase (d Q Z R : ℝ) :=
  fixedMix gridMass (gridMass / gridRadiusLower Q) (gridProfileLogBase d γ₁ Q) Z R

private theorem gridMixBase_nonneg (d Q : ℝ) (hZ : 0 ≤ Z) (hR : 0 ≤ R) :
    0 ≤ gridMixBase d Q Z R :=
  fixedMix_nonneg gridMass_pos.le (div_nonneg gridMass_pos.le (gridRadiusLower_pos Q).le)
    (gridProfileLogBase_pos d Q γ₁_pos.le).le hZ hR

private theorem gridMix_scale (hd : 0 < d) (hN : 2 ≤ N) (hR : 0 ≤ R)
    (hS : ∀ j ∈ I, 0 ≤ S j) (hs : ∑ j ∈ I, S j ≤ Z)
    (hK : ∀ j ∈ I, 0 ≤ J' j ∧ J' j ≤ gridProfileLogBase d γ₁ Q * m N n ^ 4) :
    let P := gridMass
    let C := gridMass / gridRadiusLower Q
    let J := gridProfileLog (pace.L d γ₁ N n) (pace.B N n) Q
    let T := ∑ j ∈ I, priorPairCoefficient (S j) (J' j) P C J
    mixCoefficient 48 P C J T R ≤ gridMixBase d Q Z R * m N n ^ 4 := by
  intro P C J T
  have hP : 0 ≤ P := gridMass_pos.le
  have hC : 0 ≤ C := div_nonneg hP (gridRadiusLower_pos Q).le
  have hJ : 0 ≤ J := zero_le_one.trans (gridProfileLog_ge _ _ _)
  have hm := adv_m_ge_one hN n
  have hj := pace.gridProfileLog_scale hd γ₁_pos.le hm Q
  have ht := priorPairCoefficient_sum_le hP hC hJ hj hS hs hK
  exact (mixCoefficient_le C hP hR hj ht).trans
    (fixedMix_scale hP hC ((Finset.sum_nonneg hS).trans hs) hR (one_le_pow₀ hm))

theorem eventual_grid_mix (hd : 0 < d) (Q : ℝ)
    (hZ : 0 ≤ Z) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {κ : Type*}, ∀ I : Finset κ, ∀ S J' : κ → ℝ,
      let b := pace.B N n
      let P := gridMass
      let C := gridMass / gridRadiusLower Q
      let J := gridProfileLog (pace.L d γ₁ N n) b Q
      let T := ∑ j ∈ I, priorPairCoefficient (S j) (J' j) P C J
      (∀ j ∈ I, 0 ≤ S j) → (∑ j ∈ I, S j ≤ Z) →
      (∀ j ∈ I, 0 ≤ J' j ∧ J' j ≤ gridProfileLogBase d γ₁ Q * m N n ^ 4) →
      mixCoefficient 48 P C J T H * b^(-mixForceDecay) ≤ 1 ∧
      mixCoefficient 48 P C J T (3*F) * b^(-mixStressDecay) ≤ η b γ₂ := by
  have hF' : 0 ≤ 3*F := by positivity
  filter_upwards [eventually_ge_atTop 2,
    eventually_polynomial_decay (pace := pace) mixForceDecay_pos
      (gridMixBase_nonneg d Q hZ hH) zero_lt_one 4,
    eventually_polynomial_decay (pace := pace) γ₂_lt_mixStressDecay
      (gridMixBase_nonneg d Q hZ hF') zero_lt_one 4] with N hN hf hs
  intro n κ I S J' b P C J T hS hz hK
  constructor
  · refine (mul_le_mul_of_nonneg_right (gridMix_scale (pace := pace) hd hN hH hS hz hK)
      (Real.rpow_pos_of_pos (pace.B_pos N n) _).le).trans ?_
    simpa using (hf n).le
  · refine (mul_le_mul_of_nonneg_right (gridMix_scale (pace := pace) hd hN hF' hS hz hK)
      (Real.rpow_pos_of_pos (pace.B_pos N n) _).le).trans ?_
    simpa [η] using (hs n).le

end CriticalNS.Scheme
