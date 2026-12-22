module

public import CriticalNS.Vortex.PositiveFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 正权重引理的有限维逆估计

在被 A 的某个常数倍控制的子空间上求逆，不除以 A，允许 A 有零点。
迭代标量上界得到单射性与逆范数界。有限维保证单射蕴含满射。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open Filter
open scoped Topology

variable {X : Type*} {A f g : X → ℝ} {B C D δ : ℝ}

def Dominated (A : X → ℝ) (C : ℝ) (f : X → ℝ) : Prop :=
  ∀ x, |f x| ≤ C * A x

theorem Dominated.mono (hf : Dominated A C f) (hA : ∀ x, 0 ≤ A x)
    (h : C ≤ D) : Dominated A D f :=
  fun x => (hf x).trans (mul_le_mul_of_nonneg_right h (hA x))

theorem Dominated.add (hf : Dominated A C f) (hg : Dominated A D g) :
    Dominated A (C + D) (f + g) := by
  intro x
  rw [Pi.add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf x) (hg x))

theorem Dominated.sub (hf : Dominated A C f) (hg : Dominated A D g) :
    Dominated A (C + D) (f - g) := by
  intro x
  rw [Pi.sub_apply, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x) (hg x))

theorem Dominated.smul (hf : Dominated A C f) (r : ℝ) :
    Dominated A (|r| * C) (r • f) := by
  intro x
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)

theorem Dominated.eq_zero (hf : Dominated A 0 f) : f = 0 := by
  funext x
  exact abs_nonpos_iff.mp (by simpa using hf x)

variable {V : Submodule ℝ (X → ℝ)} {T : V →ₗ[ℝ] V}

def weightSpace (V : Submodule ℝ (X → ℝ)) (A : X → ℝ) : Submodule ℝ V where
  carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ Dominated A C f.val}
  zero_mem' := ⟨0, le_rfl, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨D, hD, hg⟩
    exact ⟨C + D, add_nonneg hC hD, hf.add hg⟩
  smul_mem' := by
    rintro r f ⟨C, hC, hf⟩
    exact ⟨|r| * C, mul_nonneg (abs_nonneg _) hC, hf.smul r⟩

/-- 对带限函数 f 的局部要求，只需对有可用上界的函数估计。 -/
def CloseToId (T : V →ₗ[ℝ] V) (A : X → ℝ) (δ : ℝ) : Prop :=
  ∀ f : V, ∀ C : ℝ, 0 ≤ C → Dominated A C f.val →
    Dominated A (δ * C) ((T f).val - f.val)

theorem CloseToId.mono (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x)
    {η : ℝ} (h : δ ≤ η) : CloseToId T A η :=
  fun f C hC hf => (hT f C hC hf).mono hA (mul_le_mul_of_nonneg_right h hC)

theorem CloseToId.mapsTo (hT : CloseToId T A δ) (hδ : 0 ≤ δ) :
    ∀ f ∈ weightSpace V A, T f ∈ weightSpace V A := by
  rintro f ⟨C, hC, hf⟩
  have h := (hT f C hC hf).add hf
  rw [sub_add_cancel] at h
  exact ⟨δ * C + C, add_nonneg (mul_nonneg hδ hC) hC, h⟩

/-- 反复应用 |f| ≤ |Tf| + |Tf − f|，剩余项 δⁿC 逐点趋零。 -/
theorem CloseToId.inverse_bound (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) {f : V} (hf : f ∈ weightSpace V A)
    (hB : 0 ≤ B) (hb : Dominated A B (T f).val) :
    Dominated A (B / (1 - δ)) f.val := by
  obtain ⟨C, hC, hf⟩ := hf
  let L := B / (1 - δ)
  have hL : 0 ≤ L := div_nonneg hB (sub_nonneg.mpr hδ'.le)
  have heq : L = B + δ * L := by
    have hm : L * (1 - δ) = B := div_mul_cancel₀ B (sub_pos.mpr hδ').ne'
    linarith
  have hiter (n : ℕ) : Dominated A (L + δ ^ n * C) f.val := by
    induction n with
    | zero => simpa using hf.mono hA (le_add_of_nonneg_left hL)
    | succ n ih =>
      have h := hb.sub (hT f _ (by positivity) ih)
      rw [sub_sub_cancel] at h
      have hr : B + δ * (L + δ ^ n * C) = L + δ ^ (n + 1) * C := by
        rw [pow_succ]
        linarith
      rwa [hr] at h
  intro x
  have hlim : Tendsto (fun n : ℕ => (L + δ ^ n * C) * A x) atTop (𝓝 (L * A x)) := by
    simpa using (tendsto_const_nhds (x := L) |>.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').mul_const C)).mul_const (A x)
  exact ge_of_tendsto' hlim fun n => hiter n x

theorem CloseToId.eq_zero_of_map_eq_zero (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) {f : V} (hf : f ∈ weightSpace V A) (hz : T f = 0) :
    f = 0 := by
  have h := hT.inverse_bound hA hδ hδ' hf (B := 0) le_rfl (by rw [hz]; intro x; simp)
  rw [zero_div] at h
  exact Subtype.ext h.eq_zero

theorem CloseToId.injectiveOn (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    Set.InjOn T (weightSpace V A) := by
  intro f hf g hg he
  apply sub_eq_zero.mp
  exact hT.eq_zero_of_map_eq_zero hA hδ hδ' ((weightSpace V A).sub_mem hf hg)
    (by rw [map_sub, he, sub_self])

theorem CloseToId.exists_preimage [FiniteDimensional ℝ V]
    (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (y : V) (hB : 0 ≤ B) (hy : Dominated A B y.val) :
    ∃ f : V, T f = y ∧ Dominated A (B / (1 - δ)) f.val ∧
      Dominated A (δ * (B / (1 - δ))) (f.val - y.val) := by
  let S := weightSpace V A
  let R : S →ₗ[ℝ] S := T.restrict (hT.mapsTo hδ)
  have hinj : Function.Injective R := by
    intro f g he
    exact Subtype.ext (hT.injectiveOn hA hδ hδ' f.property g.property
      (congrArg Subtype.val he))
  have hsur : Function.Surjective R :=
    (LinearMap.injective_iff_surjective (K := ℝ) (V := ↥S) (f := R)).mp hinj
  have hyS : y ∈ S := ⟨B, hB, hy⟩
  obtain ⟨f, hf⟩ := hsur ⟨y, hyS⟩
  have he : T f.val = y := congrArg Subtype.val hf
  have hb := hT.inverse_bound hA hδ hδ' f.property hB (he.symm ▸ hy)
  refine ⟨f.val, he, hb, ?_⟩
  have h := hT f.val _ (div_nonneg hB (sub_nonneg.mpr hδ'.le)) hb
  rw [he] at h
  intro x
  rw [Pi.sub_apply, abs_sub_comm]
  exact h x

/-- 距离 A 至多 αA 的目标值。下界在 2δ + α ≤ 1 时非负。 -/
theorem CloseToId.preimage_sandwich [FiniteDimensional ℝ V] {α : ℝ}
    (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hα : 0 ≤ α) (y : V) (hy : Dominated A α (y.val - A)) :
    ∃ f : V, T f = y ∧ ∀ x,
      (1 - α - 2 * δ) / (1 - δ) * A x ≤ f.val x ∧
        f.val x ≤ (1 + α) / (1 - δ) * A x := by
  have hbase : Dominated A 1 A := fun x => by rw [abs_of_nonneg (hA x), one_mul]
  have hb := hbase.add hy
  rw [add_sub_cancel] at hb
  obtain ⟨f, hf, hu, he⟩ := hT.exists_preimage hA hδ hδ' y (by positivity) hb
  refine ⟨f, hf, fun x => ⟨?_, (le_abs_self _).trans (hu x)⟩⟩
  have hc : (1 - α - 2 * δ) / (1 - δ) = 1 - α - δ * ((1 + α) / (1 - δ)) := by
    field_simp
    ring
  rw [hc]
  have h₁ := (abs_le.mp (hy x)).1
  have h₂ := (abs_le.mp (he x)).1
  rw [Pi.sub_apply] at h₁ h₂
  linarith

theorem sandwich_threshold {α : ℝ} (hδ : δ < 1) :
    (0 ≤ (1 - α - 2 * δ) / (1 - δ) ↔ 2 * δ + α ≤ 1) ∧
    (1 / 2 ≤ (1 - α - 2 * δ) / (1 - δ) ↔ 3 * δ + 2 * α ≤ 1) ∧
    ((1 + α) / (1 - δ) ≤ 3 / 2 ↔ 3 * δ + 2 * α ≤ 1) := by
  have hp := sub_pos.mpr hδ
  rw [le_div_iff₀ hp, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · constructor <;> intro <;> linarith
  · constructor <;> constructor <;> intro <;> linarith

theorem target_mem {H : X → Mat} (ha : A ∈ V)
    (hh : ∀ i j, (fun x => H x i j) ∈ V) (d : Dir) :
    (fun x => target (A x) (H x) d) ∈ V :=
  V.add_mem ha (V.smul_mem (orientation d) (hh d.1 d.2))

/-- 只要每个方向的路径平均与恒等算子的加权距离至多 1/6，
便可在原有的同一个有限维函数空间里得到九个正权重。 -/
theorem exists_positive_weights [FiniteDimensional ℝ V] {H : X → Mat}
    (T : Dir → V →ₗ[ℝ] V) (hT : ∀ d, CloseToId (T d) A (1 / 6))
    (ha : A ∈ V) (hh : ∀ i j, (fun x => H x i j) ∈ V)
    (hs : ∀ x i j, H x i j = H x j i)
    (hb : ∀ x i j, |H x i j| ≤ A x / 4) :
    ∃ m : Dir → V,
      (∀ d x, (T d (m d)).val x = target (A x) (H x) d) ∧
      (∀ d x, A x / 2 ≤ (m d).val x ∧ (m d).val x ≤ 3 * A x / 2) ∧
      (∀ x i j, ∑ d, (T d (m d)).val x * dyad d i j =
        H x i j + 3 * A x * Hill.axis i j) := by
  have hA (x : X) : 0 ≤ A x := by linarith [hb x 0 0, abs_nonneg (H x 0 0)]
  let y (d : Dir) : V := ⟨_, target_mem ha hh d⟩
  have hy (d : Dir) : Dominated A (1 / 4) ((y d).val - A) := by
    intro x
    change |A x + coefficient d (H x) - A x| ≤ _
    rw [add_sub_cancel_left, coefficient_abs]
    linarith [hb x d.1 d.2]
  have hpre (d : Dir) := (hT d).preimage_sandwich hA (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (y d) (hy d)
  choose m hm hbound using hpre
  have he (d : Dir) (x : X) : (T d (m d)).val x = target (A x) (H x) d := by
    rw [hm]
  refine ⟨m, he, ?_, ?_⟩
  · intro d x
    constructor <;> linarith [hbound d x]
  · intro x i j
    simp_rw [he]
    exact target_identity (hs x) _ _ _

end CriticalNS.Scheme
