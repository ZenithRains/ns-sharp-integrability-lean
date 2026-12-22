module

public import CriticalNS.Correction.DampedJoint
public import CriticalNS.Correction.DampedCutoff
public import CriticalNS.Correction.PrefixEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 同一选取在两种时间方案中的应用

none 表示不截断，some T 只改变终值时刻 t 所用的权重。
输运终点 σ 决定活跃前缀，热势与权重均留在 t。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {o q : ℤ} {L ℓ B A p c a b σ t : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {Y : ℤ → ℝ → Slice} {T : Option ℝ} {hc : c < 1/4} {w : Bands L ℓ}

def timeWeights (T : Option ℝ) (s : ℤ → ℝ) : ℤ → ℝ → ℝ :=
  T.elim (fun _ _ => 1) (fun r => timeWeight r s)

def variationFactor (T : Option ℝ) : ℝ := T.elim 1 (fun _ => 2)

theorem variationFactor_bounds (T : Option ℝ) : 1 ≤ variationFactor T ∧ variationFactor T ≤ 2 := by
  cases T <;> norm_num [variationFactor]

theorem timeWeights_smooth (T : Option ℝ) (s : ℤ → ℝ) (j : ℤ) :
    ContDiff ℝ 1 (timeWeights T s j) := by
  cases T with
  | none => exact contDiff_const
  | some r => exact contDiff_timeWeight r s j

theorem timeWeights_self (T : Option ℝ) (s : ℤ → ℝ) (j : ℤ) :
    timeWeights T s j (s j) = 1 := by
  cases T with
  | none => rfl
  | some r => exact timeWeight_self r s j

theorem abs_timeWeights_le (T : Option ℝ) (s : ℤ → ℝ) (j : ℤ) (t : ℝ) :
    |timeWeights T s j t| ≤ 1 := by
  cases T with
  | none => exact abs_one.le
  | some r => exact abs_timeWeight_le r s j t

theorem abelMass_timeWeights (hT : ∀ r ∈ T, 0 < r)
    (hs : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ)) (t : ℝ) :
    abelMass o q (fun j => timeWeights T s j t) ≤ variationFactor T := by
  cases T with
  | none => exact abelMass_free o q
  | some r => exact abelMass_timeWeight (hT r (by simp)) hs t

def stepTopConstant (P A p : ℝ) (hc : c < 1/4) (T : Option ℝ) : ℝ :=
  prefixTopConstant (selectionDepth P) 3
    (blockCoefficient p hc * A * Real.log P ^ 10) (variationFactor T)

theorem stepTopConstant_nonneg (P : ℝ) (hA : 0 ≤ A) (hp : 0 < p)
    (hc : c < 1/4) (T : Option ℝ) : 0 ≤ stepTopConstant P A p hc T := by
  have hb := blockCoefficient_nonneg hp hc
  exact prefixTopConstant_nonneg (by positivity)
    (zero_le_one.trans (variationFactor_bounds T).1) _ _

theorem stepTopConstant_le {P : ℝ} (hP : 4 ≤ P) (hA : 0 ≤ A) (hp : 0 < p)
    (hc : c < 1/4) (T : Option ℝ) :
    stepTopConstant P A p hc T ≤ intervalCoefficient p hc * A * Real.log P ^ 11 := by
  have hb := blockCoefficient_nonneg hp hc
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl := Real.log_pos (by linarith : 1 < P)
  unfold stepTopConstant prefixTopConstant
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (variationFactor_bounds T).2 (selectionDepth_add_one hP)
      (by positivity) zero_le_two) ENNReal.toReal_nonneg) (by positivity)).trans_eq ?_
  unfold intervalCoefficient
  ring

theorem JointBound.distribution (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (T : Option ℝ) (l : List Axis) (x : Torus) :
    let I := Finset.Ico o q
    let r₀ := coarseRadius B (wavelength L w)
    let P := fun r => partialsSlice l (prefixSolution L r₀ v a b I s (timeWeights T s) Y r r) x
    let D := fun r => partialsSlice l (prefixSlope (√B)⁻¹ L r₀ v a b I s (timeWeights T s) Y r) x
    IntegrableOn P (Icc a b) ∧ IntegrableOn D (Icc a b) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ b = 0 →
        (∫ r in Icc a b, φ r • D r + deriv φ r • P r) =
          ∑ j ∈ I, φ (s j) • partialsSlice l (Y j (s j)) x := by
  have hd := wavelength_pos hL w
  exact prefix_distribution hd hL (hd.trans_le (coarseRadius_ge hB hd)) hv.continuous hs
    (R := fun _ => A * Scale.τ B) h.1 (fun j _ => timeWeights_smooth T s j)
    (fun j _ => timeWeights_self T s j) l x

theorem JointBound.top (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hT : ∀ r ∈ T, 0 < r) (hσ : σ ∈ Icc a b) (ht : σ ≤ t) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y σ t
    let P := stepTopConstant (selectionP I.card B L ℓ) A p hc T
    SmoothSlice H ∧ sliceNorm L d 3 ∞ H ≤
      ENNReal.ofReal (P * Scale.τ B * (d^2)⁻¹ * sigma d *
        Real.exp (-(p / bandTime d (√B)⁻¹ * (t-σ)))) := by
  have hB' := zero_lt_one.trans_le hB
  have hd := wavelength_pos hL w
  have hcst := blockCoefficient_nonneg hp hc
  obtain ⟨hD,hN,_⟩ := selectionP_bounds hB'.le hL hℓ (Finset.Ico o q).card
  exact hv.prefix_Ainf hB' hL hd (coarseRadius_ge hB hd) (by decide : 3 ≤ 6)
    hσ ht (by positivity) hp.le h.2.1 ho (selection_grid_covers (by linarith) hN) hm
    (fun j hj _ => hs j hj) (fun j hj _ => (h.1 j hj).smooth hd hL t)
    (fun _ _ hr _ => abelMass_timeWeights hT
      (hm.mono (Finset.coe_subset.mpr (Finset.Ico_subset_Ico le_rfl hr))) t)


variable {γ z : ℝ}

theorem JointBound.one (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hA : 0 ≤ A) (hc₀ : 0 < c) (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (T : Option ℝ) (hσ : σ ∈ Icc a b) (ht : σ ≤ t) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y σ t
    SmoothSlice H ∧ sliceNorm L d 3 1 H ≤ ENNReal.ofReal
      (prefixOneConstant B γ A 1 hc 3 * (√B * d^3 * sigma d) *
        Real.exp (-(c / bandTime d (√B)⁻¹ * (t-σ)))) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL w
  exact hv.prefix_Aone hL hB' (hℓ.trans ((mem_retained hℓ').mp w.property))
    (coarseRadius_ge hB hd) (by decide : 3 ≤ 6) hσ ht (fun j hj _ => hs j hj)
    hsp hc₀ hc hA zero_le_one (fun j _ _ => abs_timeWeights_le T s j t)
    (fun j hj _ => h.1 j hj)

/-- 两端在同一组选项上的插值常数。z 是配对估计中自由的分界参数。 -/
def selectedCommutatorConstant (B γ D A p : ℝ) (hc : c < 1/4) (T : Option ℝ) (z : ℝ) : ℝ :=
  commutatorConstant 1 z *
    (stepTopConstant D A p hc T ^ (2/3 : ℝ) * prefixOneConstant B γ A 1 hc 3 ^ (1/3 : ℝ))

theorem selectedCommutatorConstant_nonneg (hB : 0 < B) (hA : 0 ≤ A) (hp : 0 < p)
    (hc₀ : 0 < c) (hc : c < 1/4) (hz : 0 < z) (γ D : ℝ) (T : Option ℝ) :
    0 ≤ selectedCommutatorConstant B γ D A p hc T z := by
  have hu := stepTopConstant_nonneg D hA hp hc T
  have ha := prefixOneConstant_nonneg hB hA zero_le_one hc₀ hc γ 3
  have hm := commutatorConstant_nonneg 1 hz.le
  unfold selectedCommutatorConstant
  positivity

theorem JointBound.commutator (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b)
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ √B) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let E := commutatorError (√B)⁻¹ L (coarseRadius B d) v a b I s (timeWeights T s) Y t
    let C := selectedCommutatorConstant B γ (selectionP I.card B L ℓ) A p hc T z
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal
      (C * commutatorScale B d (3/2) * heatWindow d (√B)⁻¹ ((2*p+c)/3) a t) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL w
  exact hv.commutator_heat_impulses hL hB' (hℓ.trans ((mem_retained hℓ').mp w.property))
    (coarseRadius_ge hB hd) hz (by decide : 2 + 1 ≤ 6) ht (fun j hj _ => (hs j hj).1) hsp hΔ
    hA zero_le_one (stepTopConstant_nonneg _ hA hp hc T) hc₀ hc (by positivity : 0 < (2*p+c)/3)
    (fun j _ _ => abs_timeWeights_le T s j t) (fun j hj _ => h.1 j hj)
    (fun r hr => (h.top hv hB hL hℓ' hA hp ho hs hm hT
      (σ := r) ⟨hr.1,hr.2.trans ht.2⟩ hr.2).2)


/-- 保留交换项真实的统一幂次。对一阶物理导数额外损失 d⁻¹。 -/
theorem JointBound.commutator_public (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b)
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ √B) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let E := commutatorError (√B)⁻¹ L (coarseRadius B d) v a b I s (timeWeights T s) Y t
    let C := selectedCommutatorConstant B Scale.γ₂ (selectionP I.card B L ℓ) A p hc T z
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal
      (C * B ^ (-Scale.commutatorDecay) * ((2 * p + c) / 3)⁻¹) ∧
    ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 E ≤ ENNReal.ofReal
      (C * B ^ (-Scale.commutatorForceDecay) * ((2 * p + c) / 3)⁻¹) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  exact commutator_public_bound hB' (hℓ.trans ((mem_retained hℓ').mp w.property))
    (by positivity : 0 < (2*p+c)/3)
    (selectedCommutatorConstant_nonneg hB' hA hp hc₀ hc hz _ _ T)
    (h.commutator hv hB hL hℓ hA hp hc₀ hz ho hs hm hsp hT ht hΔ)

end CriticalNS.Damped
