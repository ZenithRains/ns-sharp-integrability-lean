module

public import CriticalNS.Correction.PeriodicPulse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
有穷个脉冲的能量。精确展开有序交叉对，允许不同的配对及对角误差。
空集时公式同样成立。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier
open scoped Real RealInnerProductSpace

variable {l : ℝ} {u v z : Slice} {ι : Type*} {I : Finset ι} {w : ι → Slice}

def energyPair (l : ℝ) (u v : Slice) := ∫ x, ⟪u x,v x⟫ ∂boxVolume l

theorem energyPair_comm (l : ℝ) (u v : Slice) : energyPair l u v = energyPair l v u := by
  unfold energyPair
  simp_rw [real_inner_comm (v _) (u _)]

theorem energyPair_self (l : ℝ) (u : Slice) :
    energyPair l u u = ∫ x, ‖u x‖^2 ∂boxVolume l := by
  simp only [energyPair, real_inner_self_eq_norm_sq]

theorem energyPair_integrable (hu : SmoothSlice u) (hv : SmoothSlice v) (l : ℝ) :
    Integrable (fun x => ⟪u x, v x⟫) (boxVolume l) :=
  (hu.continuous.inner hv.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem energyPair_add (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hz : SmoothSlice z) (l : ℝ) :
    energyPair l (u+v) z = energyPair l u z + energyPair l v z := by
  simp only [energyPair, Pi.add_apply, inner_add_left]
  exact integral_add (energyPair_integrable hu hz l) (energyPair_integrable hv hz l)

theorem energyPair_sum_left (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hv : SmoothSlice v) (l : ℝ) :
    energyPair l (∑ i ∈ I, w i) v = ∑ i ∈ I, energyPair l (w i) v := by
  simp only [energyPair, Finset.sum_apply, sum_inner]
  exact integral_finsetSum _ (fun i hi => energyPair_integrable (hw i hi) hv l)

theorem energyPair_sum_right (hu : SmoothSlice u)
    (hw : ∀ i ∈ I, SmoothSlice (w i)) (l : ℝ) :
    energyPair l u (∑ i ∈ I, w i) = ∑ i ∈ I, energyPair l u (w i) := by
  rw [energyPair_comm, energyPair_sum_left hw hu]
  exact Finset.sum_congr rfl fun i _ => energyPair_comm _ _ _

theorem energy_diagonal [DecidableEq ι] (hw : ∀ i ∈ I, SmoothSlice (w i)) (l : ℝ) :
    (∫ x, ‖(∑ i ∈ I, w i) x‖^2 ∂boxVolume l) =
      ∑ i ∈ I, ((∫ x, ‖w i x‖^2 ∂boxVolume l) +
        ∑ j ∈ I.erase i, energyPair l (w i) (w j)) := by
  rw [← energyPair_self, energyPair_sum_left hw (smoothSlice_sum I hw)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [energyPair_sum_right (hw i hi) hw, ← Finset.add_sum_erase I _ hi, energyPair_self]

theorem energy_cross_bound [DecidableEq ι]
    {U E m : ι → ℝ} {D : ι → ι → ℝ}
    (hu : SmoothSlice u) (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hc : ∀ i ∈ I, |energyPair l u (w i)| ≤ U i)
    (he : ∀ i ∈ I, |(∫ x, ‖w i x‖^2 ∂boxVolume l) - m i| ≤ E i)
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → |energyPair l (w i) (w j)| ≤ D i j) :
    |energyPair l u (∑ i ∈ I, w i)| +
      |(∫ x, ‖(∑ i ∈ I, w i) x‖^2 ∂boxVolume l) - ∑ i ∈ I, m i| ≤
      ∑ i ∈ I, (U i + (E i + ∑ j ∈ I.erase i, D i j)) := by
  rw [energyPair_sum_right hu hw, energy_diagonal hw, ← Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hc))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_))
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add (he i hi)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)))
  exact hp i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)

theorem energy_cross_uniform {U E D : ℝ} {m : ι → ℝ}
    (hu : SmoothSlice u) (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hc : ∀ i ∈ I, |energyPair l u (w i)| ≤ U)
    (he : ∀ i ∈ I, |(∫ x, ‖w i x‖^2 ∂boxVolume l) - m i| ≤ E)
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → |energyPair l (w i) (w j)| ≤ D) :
    |energyPair l u (∑ i ∈ I, w i)| +
      |(∫ x, ‖(∑ i ∈ I, w i) x‖^2 ∂boxVolume l) - ∑ i ∈ I, m i| ≤
      (I.card : ℝ) * (U + (E + ((I.card - 1 : ℕ) : ℝ) * D)) := by
  classical
  refine (energy_cross_bound (U := fun _ => U) (E := fun _ => E) (D := fun _ _ => D)
    hu hw hc he hp).trans_eq ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]

theorem energy_increment (hu : SmoothSlice u) (hv : SmoothSlice v) (l : ℝ) :
    (∫ x, ‖(u+v) x‖^2 ∂boxVolume l) - (∫ x, ‖u x‖^2 ∂boxVolume l) =
      2 * energyPair l u v + (∫ x, ‖v x‖^2 ∂boxVolume l) := by
  rw [← energyPair_self, ← energyPair_self, ← energyPair_self,
    energyPair_add hu hv (hu.add hv), energyPair_comm l u (u+v),
    energyPair_comm l v (u+v), energyPair_add hu hv hu, energyPair_add hu hv hv,
    energyPair_comm l v u]
  ring

theorem energy_increment_bound {M : ℝ} (hu : SmoothSlice u) (hv : SmoothSlice v) (l : ℝ) :
    |(∫ x, ‖(u+v) x‖^2 ∂boxVolume l) - (∫ x, ‖u x‖^2 ∂boxVolume l) - M| ≤
      2 * |energyPair l u v| + |(∫ x, ‖v x‖^2 ∂boxVolume l) - M| := by
  rw [energy_increment hu hv, add_sub_assoc]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)])

end CriticalNS.Pulse
