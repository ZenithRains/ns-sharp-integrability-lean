module

public import CriticalNS.Correction.DampedLog
public import CriticalNS.Correction.DampedWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 选取后的全部连续区间与两时间估计

同一选择同时适用于后给的权重、任意真实子区间及覆盖该子区间和输运终点
的任意窗口。热终值 t 没有上限。对全时定义的旧速度可直接用最短所需窗口。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier Set
open scoped ENNReal

variable {o q i j : ℤ} {L d r₀ a b σ t C A p c P S rate : ℝ}
  {v : Velocity} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice}

def weightVariation (i j : ℤ) (h : i < j) (ω : ℤ → ℝ) : ℝ :=
  (Finset.Ico i j).sup' ⟨i, Finset.mem_Ico.mpr ⟨le_rfl,h⟩⟩ (fun m => |ω m|) +
    ∑ m ∈ Finset.Ico i (j-1), |ω (m+1) - ω m|

theorem abelMass_le_variation (h : i < j) (ω : ℤ → ℝ) :
    abelMass i j ω ≤ weightVariation i j h ω :=
  abelMass_le h (fun _ hm => Finset.le_sup' (fun m => |ω m|) hm)

theorem selection_grid_covers (hP : 0 < P) (hN : ((Finset.Ico o q).card : ℝ) ≤ P) :
    q ≤ o + 2 ^ selectionDepth P := by
  have h : (Finset.Ico o q).card ≤ 2 ^ selectionDepth P := by
    exact_mod_cast hN.trans (le_pow_selectionDepth hP)
  rw [Int.card_Ico] at h
  have h' : (((q-o).toNat : ℕ) : ℤ) ≤ 2 ^ selectionDepth P := by exact_mod_cast h
  omega

/-- 使用 Abel 的较小端点系数。公开版的最大权重系数由其直接推出。 -/
def ChosenIntervals (o q : ℤ) (L d r₀ : ℝ) (v : Velocity) (s : ℤ → ℝ)
    (Y : ℤ → ℝ → Slice) (C rate : ℝ) : Prop :=
  ∀ ⦃i j : ℤ⦄, o ≤ i → i < j → j ≤ q →
  ∀ ⦃a b σ t : ℝ⦄, TransportOn v a b → σ ∈ Icc a b → σ ≤ t →
    (∀ m ∈ Finset.Ico i j, s m ∈ Icc a b) → (∀ m ∈ Finset.Ico i j, s m ≤ σ) →
  ∀ ω : ℤ → ℝ,
    sliceNorm L d 3 ∞ (∑ m ∈ Finset.Ico i j, ω m • transportedAtom L r₀ v a b s Y σ t m) ≤
      ENNReal.ofReal (abelMass i j ω * (C * Real.exp (-(rate*(t-σ)))))

theorem SelectedBlocks.chosen_log (hP : 4 ≤ P) (hN : ((Finset.Ico o q).card : ℝ) ≤ P)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀)
    (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1/4) (hS : 0 ≤ S) (hrate : 0 ≤ rate)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ m ∈ Finset.Ico o q, s m ∈ Icc a b)
    (hY : ∀ m ∈ Finset.Ico o q, ∀ t, SmoothSlice (Y m t))
    (hsel : SelectedBlocks o (selectionDepth P) (Finset.Ico o q) L d r₀ 3 v a b s Y
      (blockCoefficient p hc * A * Real.log P ^ 10 * S) rate) :
    ChosenIntervals o q L d r₀ v s Y
      (intervalCoefficient p hc * A * Real.log P ^ 11 * S) rate := by
  intro i j hi _ hj a' b' σ t hv' hσ ht hs' hprev ω
  have hsub := Finset.Ico_subset_Ico hi hj
  have hq := selection_grid_covers (by linarith : 0 < P) hN
  have hsel' := hsel.window hL (hd.trans_le hr) hv hv'.continuous hsub
    (fun m hm => hs m (hsub hm)) hs'
  have hcst := blockCoefficient_nonneg hp hc
  have hb := hv'.chosen_weighted hL hd hr (by decide : 3 ≤ 6) hσ ht (by positivity)
    hrate hsel' hi (hj.trans hq) (by exact Finset.Subset.refl _) hs' hprev
    (fun m hm => hY _ (hsub hm) t) ω
  refine hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
    (abelMass_nonneg _ _ _)))
  refine (le_of_eq ?_).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (intervalCoefficient_log hP hA hp hc o i) hS) (Real.exp_pos _).le
  ring

theorem ChosenIntervals.with_variation (h : ChosenIntervals o q L d r₀ v s Y C rate)
    (hC : 0 ≤ C) (hi : o ≤ i) (hij : i < j) (hj : j ≤ q)
    (hv : TransportOn v a b) (hσ : σ ∈ Icc a b) (ht : σ ≤ t)
    (hs : ∀ m ∈ Finset.Ico i j, s m ∈ Icc a b)
    (hprev : ∀ m ∈ Finset.Ico i j, s m ≤ σ) (ω : ℤ → ℝ) :
    sliceNorm L d 3 ∞ (∑ m ∈ Finset.Ico i j, ω m • transportedAtom L r₀ v a b s Y σ t m) ≤
      ENNReal.ofReal (weightVariation i j hij ω * (C * Real.exp (-(rate*(t-σ))))) :=
  (h hi hij hj hv hσ ht hs hprev ω).trans <| ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (abelMass_le_variation hij ω) (by positivity))

theorem ChosenIntervals.unweighted (h : ChosenIntervals o q L d r₀ v s Y C rate)
    (hi : o ≤ i) (hij : i < j) (hj : j ≤ q)
    (hv : TransportOn v a b) (hσ : σ ∈ Icc a b) (ht : σ ≤ t)
    (hs : ∀ m ∈ Finset.Ico i j, s m ∈ Icc a b)
    (hprev : ∀ m ∈ Finset.Ico i j, s m ≤ σ) :
    sliceNorm L d 3 ∞ (∑ m ∈ Finset.Ico i j, transportedAtom L r₀ v a b s Y σ t m) ≤
      ENNReal.ofReal (C * Real.exp (-(rate*(t-σ)))) := by
  simpa [abelMass_eq hij] using h hi hij hj hv hσ ht hs hprev (fun _ => 1)

/-- 对全时定义的漂移，不指定环境窗口。取从最早起点到 σ 的窗口即可。 -/
theorem ChosenIntervals.all_times (h : ChosenIntervals o q L d r₀ v s Y C rate)
    (hC : 0 ≤ C) (hi : o ≤ i) (hij : i < j) (hj : j ≤ q)
    (hv : Continuous (Function.uncurry v)) (hvsm : ∀ r, SmoothSlice (v r))
    (hdiv : ∀ r, divergenceX (v r) = 0)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (ht : σ ≤ t) (hprev : ∀ m ∈ Finset.Ico i j, s m ≤ σ) (ω : ℤ → ℝ) :
    sliceNorm L d 3 ∞
      (∑ m ∈ Finset.Ico i j, ω m • transportedAtom L r₀ v (s i) σ s Y σ t m) ≤
        ENNReal.ofReal (weightVariation i j hij ω * (C * Real.exp (-(rate*(t-σ))))) := by
  have hsub := Finset.Ico_subset_Ico hi hj
  have hmem : i ∈ Finset.Ico i j := Finset.mem_Ico.mpr ⟨le_rfl,hij⟩
  exact h.with_variation hC hi hij hj (transportOn_of_global hv hvsm hdiv _ _)
    (right_mem_Icc.mpr (hprev i hmem)) ht
    (fun m h => ⟨hm (hsub hmem) (hsub h) (Finset.mem_Ico.mp h).1, hprev _ h⟩) hprev ω

end CriticalNS.Damped
