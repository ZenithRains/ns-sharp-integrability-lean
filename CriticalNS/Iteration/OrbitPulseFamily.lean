module

public import CriticalNS.Iteration.PulseEnergyCross
public import CriticalNS.Vortex.OrbitHill
public import CriticalNS.Vortex.OrbitPlacement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
将旋转轨道展开为成对编号。每个代表带 24 个副本。
能量、补偿核下界及分离条件由同一个编号集和同一个时刻的几何给出。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Rotations Energy
open scoped Real

variable {ι κ : Type*} {I : Finset ι} {J : ι → Finset κ}
  {A r : ι → ℝ} {ξ : ι → Vec} {X : ι → Torus} {K : Hill.Kernel} {u v z : Slice}
  {l b d P F G Q M γ C D : ℝ}

def copies (I : Finset ι) := I ×ˢ (Finset.univ : Finset Gamma)

theorem copies_mem {p : ι × Gamma} : p ∈ copies I ↔ p.1 ∈ I := by
  simp [copies]

theorem copies_card (I : Finset ι) : (copies I).card = I.card * 24 := by
  simp [copies]

theorem copies_separated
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

theorem rotated_core_bound (he : Equivariant u) {x : Torus}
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

theorem orbit_packet (l b : ℝ) (I : Finset ι) (A r : ι → ℝ) (K : Hill.Kernel)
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
