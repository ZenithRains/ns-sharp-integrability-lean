module

public import CriticalNS.Iteration.DampedRemainder
public import CriticalNS.Iteration.StepInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 由物理归纳条件取得局域方程

旧速度先作 Leray 投影，再换单位。静止区、涡量支撑和能量在所有时刻成立。
时间导数、局域方程及其两种误差界共用一个满测集。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale MeasureTheory Set Filter
open scoped Real NNReal

variable {D l b a c q α β t : ℝ} {n k : ℕ} {E : ℝ → ℝ}

theorem Scale.moving_projected_at (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (α β : ℝ) {Z : Velocity}
    (hz : SmoothSlice (Z t)) (hR : 0 < extendedRadius E c b a q t)
    (hD : 0 < D) (heq : D = b/a) :
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    m.projected Z t = gateTime E b a q t •
      leray (unitLocal (div_pos hR hD) (layerCut n D (R t) 13 17) (Z t)) := by
  subst D
  exact moving_projected n hE hc hsmall hb ha hq hδ α β hz

namespace Scheme

variable {W H : Velocity} {r : ℝ} {A : ℝ → Residual}

theorem LocatedInput.rescaled_quiet (h : LocatedInput n E c a W H)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (t : ℝ) (ht : energyTime E b a t ≤ 2) :
    rescaledVelocity b l (projectVelocity W) t = 0 := by
  subst a
  rw [rescaledVelocity,projectVelocity,h.quiet _ ((quiet_physical hb hl _ _ _).mp ht),
    leray_null,smul_zero]

theorem LocatedInput.rescaled_curl (h : LocatedInput n E c a W H)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (t : ℝ) (x : Torus)
    (hx : beta n * shellRadius E c b a t / (1/l) < flatDist x 0) :
    curlX (rescaledVelocity b l (projectVelocity W) t) x = 0 := by
  subst a
  rw [rescale_project h.trace.smooth,projectVelocity,curlX_leray ((h.trace.rescale hb hl).smooth t)]
  rw [radius_physical hb hl] at hx
  exact curlX_outside (fun x hx => by
    rw [rescaledVelocity,Pi.smul_apply,h.outside _ x hx,smul_zero]) x hx

theorem PhysicalBounds.rescaled_energy {V Y : Velocity}
    (h : PhysicalBounds E b a r V Y A) (hE : ∀ s, 0 ≤ E s)
    (hb : 0 < b) (hl : 0 < l) (heq : b*l = a) (t : ℝ) :
    physicalEnergy (1/l) (rescaledVelocity b l V t) ≤ energyTime E b a t := by
  subst a
  rw [rescaledVelocity_energy hb hl,energyTime,mul_div_cancel_left₀ _ hb.ne']
  have ha := mul_pos hb hl
  have he := (h.energy_gap (timeUnit b l * t)).2.1
  exact div_le_div_of_nonneg_right (sub_nonneg.mp ((le_min (hE _) ha.le).trans he)) ha.le

variable {K : ℝ≥0} {ρ P Q J : ℝ} {F G : ℝ → Residual}
  {U X Y : Bands (1/l) (wavelength (1/l) k) → Velocity}

theorem LocatedInput.localres (h : LocatedInput n E c a W H)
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
    (heT : ∀ t, EquivariantResidual (z.residual t)) :
    let D := 1/l
    let ν := (√b)⁻¹
    let v := rescaledVelocity b l (projectVelocity W)
    let v' := rescaledSlope b l (projectVelocity H)
    let A₀ := rescaledResidual b l A
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall (zero_lt_one.trans_le hb) ha hq hδ α β
    let Z := totalVelocity D U
    let T := totalVelocity D X
    let u := m.projected Z
    let u' := m.projectedSlope Z T
    let hD := one_div_pos.mpr hl
    let hlp := div_pos (wavelength_pos hD k) hD
    ∀ᵐ t ∂volume.restrict (Icc α β),
      ∃ (hR₀ : 0 < R t) (hr : R t ≤ D/40) (hv : SmoothSlice (v t))
        (hz : SmoothSlice (Z t)) (hu : SmoothSlice (u t)) (_ : SmoothSlice (u' t))
        (hy : LinearBounds D (layer n (R t) 17 / D)
          (linearForceFactor n c K P Q * linearForceSeries b (R t) k)
          (linearStressFactor n c K P Q * linearStressSeries b (R t))
          (m.linear D ν Z t)),
        let χ := gateTime E b a q t
        let C := gatedLayer n hR₀ hr χ
        let S := localResidual n hR₀ hr hlp χ hv hz hu hy.smooth (F t) (G t) (z.residual t)
        let M := localRemainder n hR₀ hr χ hv hz hu hy.smooth (z.residual t)
        StepEquation D ν (v t + u t) (v' t + u' t) (A₀ t + S) ∧
        A₀ t + S + lowResidual hlp (G t) =
          (A₀ t - C (lowResidual hlp (F t))) + (lowResidual hlp (G t) - C (lowResidual hlp (G t))) + M ∧
        DualPrice D M (remainderForce n k E c b a D q K ρ P Q J t)
          (remainderStress n k E c b a D q K ρ P Q J t) ∧
        (∀ x, HasDerivAt (fun s => u s x) (u' t x) t) := by
  intro D ν v v' A₀ R m Z T u u' hD hlp
  have hb₀ := zero_lt_one.trans_le hb
  have hD' : D = b/a := by rw [← heq]; unfold D; field_simp
  have hv : GlobalTrace v v' := h.trace.leray.rescale hb₀ hl
  have hw := h.trace.rescale hb₀ hl
  have hq₀ := h.rescaled_quiet hb₀ hl heq
  have ht := z.localres hX hab he n hE hK hc hsmall hb₀ ha hq hδ hP hQ hD'
    (fun t _ => hv.smooth t) (.of_forall fun t => gate_or_quiet hq h₀ (hq₀ t))
  filter_upwards [ht,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (h.project_eqn hb₀ hl g),ae_restrict_of_ae hv.slope] with t hi hm hA hv'
  obtain ⟨hR₀,hr,hv₀,hz,hu,hu',hy,_,heq',hd⟩ := hi
  refine ⟨hR₀,hr,hv₀,hz,hu,hu',hy,?_⟩
  intro χ C S M
  refine ⟨heq' (A₀ t) (v' t) hv' hA,localResidual_source n hR₀ hr hlp χ hv₀ hz hu hy.smooth _ _ _ _,
    ?_,hd⟩
  have hμ : (∫ x, v t x ∂dx) = 0 := by
    unfold v
    rw [rescale_project h.trace.smooth]
    exact integral_leray (hw.smooth _)
  have hdiv : divergenceX (v t) = 0 := by
    unfold v
    rw [rescale_project h.trace.smooth]
    exact divergenceX_leray (hw.smooth _)
  have hev : Equivariant (v t) := by
    unfold v
    rw [rescale_project h.trace.smooth]
    exact equivariant_leray (hw.smooth _) (equivariant_scale (h.equiv _) _)
  exact z.local_remainder_price hm n hE hc hb ha hq h₀ hℓ (hR t) hr (hℓR t) (hx t)
    K.coe_nonneg hρ hP hQ hJ hv₀ hμ hdiv
    (rescaledVelocity_laplace hb₀ hl (h.trace.leray.smooth _) (g.laplace _))
    (h.rescaled_curl hb₀ hl heq t) (g.rescaled_energy hE.nonneg hb₀ hl heq t)
    (hq₀ t) hev (he t hm) (heT t) hu
    (moving_projected_at n hE hc hsmall hb₀ ha hq hδ α β hz hR₀ hD hD') hy

end Scheme
end CriticalNS
