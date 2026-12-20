module

public import Hexagon.PlacementScale
public import Hexagon.OrbitFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 全窗口安放与中心方程。只需几何计数和两项速度乘以窗长的界。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Pulse

open Set Filter
open scoped Topology ContDiff

open Rotations Scale Metric
open scoped NNReal Classical

/-- T 为归一化时间的格长，长度单位为 l。f 是旧漂移的上界。
旧中心逐个在重叠的闭区间上比较。无需限定全部时间格的总数。 -/
theorem place_centers :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : Type*}
      (S : Finset ι) (J : ι → Finset κ) (cell : ι → ℤ) (n : ℕ)
      (a b : ι → ℝ) (a₀ b₀ : ι → κ → ℝ) (base T l ℓ d u v f : ℝ)
      (X₀ : ι → ℝ → Vec) (Y : κ → ℝ → Torus) (A : ι → ℝ → ℝ)
      (ξ : ι → Vec) (V : Velocity) (K : ι → ℝ≥0),
      0 < T → 0 < l → 0 < ℓ → l*ℓ < 1/2 → 0 < d → 0 ≤ u → 0 ≤ v → 0 ≤ f →
      (∀ i ∈ S, a i ≤ b i) →
      (∀ i ∈ S, ∀ t ∈ Icc (a i) (b i), |t - (base + T * cell i)| ≤ 2*T/3) →
      (∀ k : ℤ, (S.filter (fun i => cell i = k)).card ≤ 2) →
      (∀ i ∈ S, (J i).card ≤ 6*n) →
      (∀ i ∈ S, ∀ j ∈ J i, a₀ i j ≤ b₀ i j) →
      (∀ i ∈ S, ∀ j ∈ J i, Icc (a₀ i j) (b₀ i j) ⊆ Icc (a i) (b i)) →
      (∀ i ∈ S, ∀ j ∈ J i, TorusLipschitzOn l v (Icc (a₀ i j) (b₀ i j)) (Y j)) →
      (∀ i ∈ S, IdealMotion (Icc (a i) (b i)) (A i) (ξ i) (X₀ i)) →
      (∀ i ∈ S, ∀ t ∈ Icc (a i) (b i), l*(‖X₀ i t‖ + ℓ) ≤ 1/4) →
      (∀ i ∈ S, ContinuousOn (A i) (Icc (a i) (b i))) →
      (∀ i ∈ S, ∀ t ∈ Icc (a i) (b i), |A i t| * ‖ξ i‖ ≤ u) →
      (∀ i ∈ S, ∀ p, ContinuousOn (fun t => V t p) (Icc (a i) (b i))) →
      (∀ i ∈ S, ∀ t ∈ Icc (a i) (b i), ∀ p, ‖V t p‖ ≤ f) →
      (∀ i ∈ S, ∀ t ∈ Icc (a i) (b i), LipschitzWith (K i) (fun x => V t (scaledWrap l x))) →
      uniformCost C 5 (6*n) (4*((u+v)*T)/3) ℓ (3*d) (3*d) < 1 →
      4*T/3*f ≤ d →
      ∃ (y : ι → Vec) (X : ι → ℝ → Vec), (∀ i ∈ S, y i ∈ closedBall 0 ℓ) ∧
        (∀ i ∈ S, X i (a i) = X₀ i (a i) + y i ∧
          CenterMotion l (Icc (a i) (b i)) V (A i) (ξ i) (X i)) ∧
        FamilyApart S J (fun i => Icc (a i) (b i)) a₀ b₀ (l*d) (l*d)
          (fun i t => scaledWrap l (X i t)) Y := by
  obtain ⟨C, hC, chooseFamily⟩ := exists_family_placement
  refine ⟨C, hC, ?_⟩
  intro ι κ S J cell n a b a₀ b₀ base T l ℓ d u v f X₀ Y A ξ V K
    hT hl hℓ hsmall hd hu hv hf hab hwin hcell hJ hab₀ hsub hY h₀ hpos hA ha hV hM hK hcost hgap
  have hd₃ : 0 < 3*d := by positivity
  have hspeed (i : ι) (hi : i ∈ S) := (h₀ i hi).speed_bound (ha i hi)
  obtain ⟨y,hy,hsep⟩ := chooseFamily S J (fun i => Icc (a i) (b i)) X₀ Y a₀ b₀
    (fun _ _ => u) (fun _ _ => v) l ℓ (3*d) (3*d)
    hl hℓ hsmall hd₃ hd₃ (fun i hi => (h₀ i hi).straightOn) hpos hab₀
    (fun _ _ _ _ => add_nonneg hu hv)
    (fun i hi j hj s hs t ht => hspeed i hi s (hsub i hi j hj hs) t (hsub i hi j hj ht))
    hY (fun i hi => lt_of_le_of_lt
      (placementCost_le_windows (p := base + T*cell i) (τ := T) (n := n)
        (H := (u+v)*T) hℓ.le hd₃.le hd₃.le (by positivity)
        (neighbors_card_le_five cell hT hcell hwin hi) (hJ i hi) (hab₀ i hi)
        (fun j hj t ht => hwin i hi t (hsub i hi j hj ht)) (fun _ _ => add_nonneg hu hv)
        (fun _ _ => le_rfl)) hcost)
  obtain ⟨X,hX,hsep'⟩ := hsep.exists_centers (M := fun _ => f) (e := d) (dnew := d)
    (dold := d) hl hab hsub h₀ hA hV hM hK
    (fun i hi => (mul_le_mul_of_nonneg_left (overlap_length_le (hab i hi) (hwin i hi)) hf).trans
      (by rwa [mul_comm])) (by linarith) (by linarith)
  exact ⟨y, X, hy, hX, hsep'⟩


end Hexagon.Pulse
