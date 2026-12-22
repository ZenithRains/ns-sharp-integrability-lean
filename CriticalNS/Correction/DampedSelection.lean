module

public import CriticalNS.Correction.DampedRounding
public import CriticalNS.Correction.DampedDecode
public import CriticalNS.Vortex.HeatCenter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 同一选择控制全部二进块、波段、输运终点与热龄

W 为有限波段类型。每个真实格 j 自有有限选项 X j，
但选择不能随波段、位置、偏导、输运终点或热龄改变。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set

variable {I : Finset ℤ} {X : ↥I → Type} {W : Type}
  {P : ∀ j, X j → ℝ} {Y : ∀ j, X j → W → ℝ → Slice}
  {L ν τ p c a b A : ℝ} {d r₀ : W → ℝ} {v : Velocity} {s : ℤ → ℝ}
  {o : ℤ} {h : ℕ}

abbrev Feature (W : Type) := W × ↥(words 3) × Axis

def width (L : ℝ) (d : W → ℝ) (e : Feature W) := d e.1 / L

def featureColumn (o : ℤ) (L : ℝ) (d r₀ : W → ℝ) (ν τ p : ℝ) (v : Velocity)
    (a b : ℝ) (s : ℤ → ℝ) (Y : ∀ j, X j → W → ℝ → Slice)
    (j : ↥I) (l : X j) (z : Index) (e : Feature W) (t : ℝ) : Torus → ℝ :=
  scaledEntry (width L d e) e.2.1 e.2.2
    (ageColumn L (d e.1) (r₀ e.1) ν τ p v a b (s j) (lastTime o z s) (Y j l e.1) t)

def selectedInput (Y : ∀ j, X j → W → ℝ → Slice) (k : ∀ j, X j) (w : W)
    (j : ℤ) : ℝ → Slice := if hj : j ∈ I then Y ⟨j,hj⟩ (k ⟨j,hj⟩) w else 0

@[simp] theorem selectedInput_apply (Y : ∀ j, X j → W → ℝ → Slice)
    (k : ∀ j, X j) (w : W) (j : ↥I) :
    selectedInput Y k w j = Y j (k j) w := by
  simp [selectedInput, j.property]

theorem selectedInput_heat (hY : ∀ (j : ↥I) l w, HeatImpulse L (d w) ν (s j) (A*τ) (Y j l w))
    (k : ∀ j, X j) (w : W) (j : ℤ) (hj : j ∈ I) :
    HeatImpulse L (d w) ν (s j) (A*τ) (selectedInput Y k w j) := by
  rw [selectedInput, dite_eq_left hj]
  exact hY _ _ _

theorem TransportOn.control_featureColumn (hv : TransportOn v a b)
    (hL : 0 < L) (hd : ∀ w, 0 < d w) (hr : ∀ w, d w ≤ r₀ w)
    (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hm : MonotoneOn s (↑I : Set ℤ))
    (hY : ∀ (j : ↥I) l w, HeatImpulse L (d w) ν (s j) (A*τ) (Y j l w))
    (j : ↥I) (l : X j) (z : Index) (hsub : block o z ⊆ I) (hj : j.val ∈ block o z)
    (e : Feature W) :
    ColumnControl (width L d e) (columnConstant 6 p A hc')
      (featureColumn o L d r₀ ν τ p v a b s Y j l z e) :=
  hv.control_ageColumn hL (hd e.1) (hr e.1) (hs j j.property) (lastTime_mem hs hsub)
    (le_lastTime hm hsub hj) hν hτ hA (hY j l e.1) hp hc hc' _
    (mem_words.mp e.2.1.property) _

variable [∀ j, Fintype (X j)]

theorem featureColumn_center
    (hL : 0 < L) (hd : ∀ w, 0 < d w) (hr : ∀ w, d w ≤ r₀ w)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ (j : ↥I) l w, HeatImpulse L (d w) ν (s j) (A*τ) (Y j l w))
    (h0 : ∀ j w t, (∑ l, P j l • Y j l w t) = 0)
    (p : ℝ) (j : ↥I) (z : Index) (hsub : block o z ⊆ I) (e : Feature W) :
    (∑ l, P j l • featureColumn o L d r₀ ν τ p v a b s Y j l z e) = 0 := by
  funext t x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have he := ageColumn_center (F := fun l => Y j l e.1)
    (h0 j e.1) L (d e.1) (r₀ e.1) ν τ p v a b (s j) (lastTime o z s) t
  refine scaledEntry_center ?_ he (width L d e) e.2.1 e.2.2 x
  intro l
  exact (smooth_dyadic_solution hL ((hd _).trans_le (hr e.1)) hv (lastTime_mem hs hsub)
    (hs j j.property) (((hY j l e.1).smooth (hd _) hL _).smul _)).smul _

variable [Fintype W]

/-- 单个波段在所有试验共用的矩阵中所得的界，不含反归一化因子。 -/
def chosenConstant (h n m N : ℕ) (L : ℝ) (d : W → ℝ) (C : ℝ) (w : W) : ℝ :=
  40 * √3 * (reconstructionCost n m * (2 * columnBudget h n m (width L d) C) +
    samplingError n m (d w / L) * (N * C))

theorem chosenConstant_nonneg (hL : 0 < L) (hd : ∀ w, 0 < d w) {C : ℝ} (hC : 0 ≤ C)
    (h n m N : ℕ) (w : W) : 0 ≤ chosenConstant h n m N L d C w := by
  let e : Feature W := (w,⟨[],by simp⟩,0)
  have h₀ (z : Feature W) : 0 < width L d z := div_pos (hd _) hL
  exact mul_nonneg (by positivity) (sampleCost_nonneg h₀ hC h n m N e)

/-- 一次组选取在全部三阶偏导、所有压缩热龄和所有二进块上成立。
无需对每个频带重复选取选项。 -/
theorem TransportOn.select_blocks (hv : TransportOn v a b)
    (hL : 0 < L) (hd : ∀ w, 0 < d w) (hr : ∀ w, d w ≤ r₀ w)
    (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hm : MonotoneOn s (↑I : Set ℤ))
    (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hY : ∀ (j : ↥I) l w, HeatImpulse L (d w) ν (s j) (A*τ) (Y j l w))
    (h0 : ∀ j w t, (∑ l, P j l • Y j l w t) = 0)
    (o : ℤ) (h n m : ℕ) :
    ∃ k : ∀ j, X j, ∀ w, SelectedBlocks o h I L (d w) (r₀ w) 3 v a b s
      (selectedInput Y k w)
      (chosenConstant h n m I.card L d (columnConstant 6 p A hc') w *
        τ * ((d w)^2)⁻¹ * sigma (d w))
      (p / bandTime (d w) ν) := by
  let F := featureColumn o L d r₀ ν τ p v a b s Y
  have hC := columnConstant_nonneg 6 hp hA hc'
  have hw (e : Feature W) : 0 < width L d e := div_pos (hd _) hL
  obtain ⟨k,hk⟩ := simultaneous_samples (o := o) (h := h) (F := F) hP hP' hw hC
    (fun j l z _ hsub hj e => hv.control_featureColumn hL hd hr hν hτ hA hp hc hc'
      hs hm hY j l z hsub hj e)
    (fun j z _ hsub _ e => featureColumn_center hL hd hr hv.continuous hs hY h0 p j z hsub e)
    n m
  refine ⟨k, fun w => ?_⟩
  let e₀ : Feature W := (w,⟨[],by simp⟩,0)
  refine selectedBlocks_of_samples hL (hd w) ((hd w).trans_le (hr w)) hν hτ hp
    (sampleCost_nonneg hw hC h n m I.card e₀) hv.continuous hs
    (fun j hj => (selectedInput_heat hY k w j hj).smooth (hd w) hL) ?_
  intro z hz hsub l hl i t ht x
  rw [← blockCells_sum hsub]
  simp_rw [selectedInput_apply]
  exact hk z hz hsub (w,⟨l,hl⟩,i) t ht x

open CriticalNS.Scheme

/-- 联合有限化只需在有限维共同测试空间中给出零均值。 -/
theorem TransportOn.select_residual_blocks {ℓ : ℝ} {G : ∀ j, X j → Residual}
    (hv : TransportOn v a b) (hL : 0 < L) (hℓ : 0 < ℓ) (hd : ∀ w, ℓ ≤ d w)
    (hr : ∀ w, d w ≤ r₀ w) (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hm : MonotoneOn s (↑I : Set ℤ))
    (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hf : ∀ j l, forceNorm (G j l) ≤ ENNReal.ofReal (A*τ))
    (hM : ∀ j l, stressNorm L (G j l) ≤ ENNReal.ofReal (A*τ))
    (h0 : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), (∑ l, P j l • G j l) φ = 0)
    (o : ℤ) (h n m : ℕ) :
    let Y := fun (j : ↥I) l w => residualInput (hℓ.trans_le (hd w)) hL ν (s j) (G j l)
    ∃ k : ∀ j, X j, ∀ w,
      (∀ j ∈ I, HeatImpulse L (d w) ν (s j) (A*τ) (selectedInput Y k w j)) ∧
      SelectedBlocks o h I L (d w) (r₀ w) 3 v a b s (selectedInput Y k w)
        (chosenConstant h n m I.card L d (columnConstant 6 p A hc') w *
          τ * ((d w)^2)⁻¹ * sigma (d w))
        (p / bandTime (d w) ν) := by
  intro Y
  have hY (j : ↥I) (l : X j) (w : W) : HeatImpulse L (d w) ν (s j) (A*τ) (Y j l w) :=
    heatImpulse_of_residual _ hL _ _ (mul_nonneg hA hτ.le) (hf j l) (hM j l)
  obtain ⟨k,hk⟩ := hv.select_blocks hL (fun w => hℓ.trans_le (hd w)) hr hν hτ hA
    hp hc hc' hs hm hP hP' hY
    (fun j w => weighted_heat_center _ hL hℓ (hd w) (h0 j)
      (fun l => ((hf j l).trans_lt ENNReal.ofReal_lt_top).ne) ν (s j))
    o h n m
  exact ⟨k, fun w => ⟨selectedInput_heat hY k w, hk w⟩⟩

end CriticalNS.Damped
