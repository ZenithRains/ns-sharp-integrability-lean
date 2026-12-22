module

public import CriticalNS.Vortex.RotationAxis
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 直线型理想路径的坏位移

ℓ 是允许位移球的半径，d 是要求的最小间距。两类理想路径均为 x + s(t) ξ。
在旋转轴的正交补内再取一个垂直于 ξ 的单位法向，沿该法向检验间距便可
消去整个参数 s。这样无需对 s 施加长度、连续性或可测性条件。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Rotations

open Module Submodule MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

/-- 体积与允许位移球体积之比。用外测度，无需预设坏集可测。 -/
def fraction (ℓ : ℝ) (S : Set Vec) : ℝ :=
  volume.real S / volume.real (closedBall (0 : Vec) ℓ)

theorem volume_displacementBall_pos {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 < volume.real (closedBall (0 : Vec) ℓ) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ hℓ).ne' measure_closedBall_lt_top.ne

def slab (n : Vec) (a ℓ w : ℝ) : Set Vec :=
  closedBall (0 : Vec) ℓ ∩ {y | |⟪n, y⟫ + a| < w}

theorem measurableSet_slab (n : Vec) (a ℓ w : ℝ) : MeasurableSet (slab n a ℓ w) := by
  apply measurableSet_closedBall.inter
  exact (isOpen_lt ((continuous_const.inner continuous_id).add continuous_const).abs
    continuous_const).measurableSet

private def translate (n : Vec) (w : ℝ) (i : ℕ) : Vec := ((i : ℝ) * (2 * w)) • n

private def copy (n : Vec) (a ℓ w : ℝ) (i : ℕ) : Set Vec :=
  (fun y => y - translate n w i) ⁻¹' slab n a ℓ w

private theorem copies_disjoint {n : Vec} (hn : ‖n‖ = 1) (a ℓ : ℝ) {w : ℝ} (hw : 0 < w)
    {i j : ℕ} (hij : i < j) : Disjoint (copy n a ℓ w i) (copy n a ℓ w j) := by
  refine Set.disjoint_left.mpr fun y hi hj => ?_
  have h₁ := (abs_lt.mp (show |⟪n, y - translate n w i⟫ + a| < w from hi.2)).2
  have h₂ := (abs_lt.mp (show |⟪n, y - translate n w j⟫ + a| < w from hj.2)).1
  simp only [translate, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one] at h₁ h₂
  have hstep : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  linarith [mul_le_mul_of_nonneg_right hstep hw.le]

private theorem copy_subset {n : Vec} (hn : ‖n‖ = 1) (a : ℝ) {ℓ w : ℝ}
    (hℓ : 0 < ℓ) (hw : 0 < w) {i : ℕ} (hi : i ≤ ⌊ℓ / (2 * w)⌋₊) :
    copy n a ℓ w i ⊆ closedBall (0 : Vec) (2 * ℓ) := by
  intro y hy
  have hy' : ‖y - translate n w i‖ ≤ ℓ := by
    simpa only [mem_closedBall, dist_zero_right] using hy.1
  have ht : ‖translate n w i‖ ≤ ℓ := by
    rw [translate, norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
    exact (le_div_iff₀ (by positivity)).mp
      ((Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity)))
  rw [mem_closedBall, dist_zero_right]
  linarith [norm_le_norm_sub_add y (translate n w i)]

/-- 沿单位法向以 2w 为间距平移，所有副本不交且落在半径 2ℓ 的球内。 -/
theorem slab_volume_le {n : Vec} (hn : ‖n‖ = 1) (a : ℝ) {ℓ w : ℝ}
    (hℓ : 0 < ℓ) (hw : 0 < w) :
    ℓ * volume.real (slab n a ℓ w) ≤ 16 * w * volume.real (closedBall (0 : Vec) ℓ) := by
  let N := ⌊ℓ / (2 * w)⌋₊ + 1
  let S := Finset.range N
  let F := copy n a ℓ w
  have hd : (↑S : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact copies_disjoint hn a ℓ hw h
    · exact (copies_disjoint hn a ℓ hw h).symm
  have hm (i : ℕ) (_ : i ∈ S) : MeasurableSet (F i) :=
    (measurableSet_slab n a ℓ w).preimage (measurable_sub_const _)
  have hb (i : ℕ) (hi : i ∈ S) : F i ⊆ closedBall (0 : Vec) (2 * ℓ) :=
    copy_subset hn a hℓ hw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have ht (i : ℕ) : volume.real (F i) = volume.real (slab n a ℓ w) :=
    (measurePreserving_sub_right volume (translate n w i)).measureReal_preimage
      (measurableSet_slab n a ℓ w).nullMeasurableSet
  have hpack : (N : ℝ) * volume.real (slab n a ℓ w) ≤
      8 * volume.real (closedBall (0 : Vec) ℓ) := by
    calc
      _ = ∑ i ∈ S, volume.real (F i) := by simp [ht, S]
      _ = volume.real (⋃ i ∈ S, F i) := (measureReal_biUnion_finset hd hm
        (fun i hi => measure_ne_top_of_subset (hb i hi) measure_closedBall_lt_top.ne)).symm
      _ ≤ volume.real (closedBall (0 : Vec) (2 * ℓ)) :=
        measureReal_mono (iUnion₂_subset hb) measure_closedBall_lt_top.ne
      _ = _ := by
        rw [Measure.addHaar_real_closedBall volume _ (by positivity),
          Measure.addHaar_real_closedBall volume _ hℓ.le, finrank_euclideanSpace_fin]
        ring
  have hN : ℓ ≤ (N : ℝ) * (2 * w) := by
    rw [← div_le_iff₀ (by positivity)]
    simpa [N] using (Nat.lt_floor_add_one (ℓ / (2 * w))).le
  calc
    _ ≤ ((N : ℝ) * (2 * w)) * volume.real (slab n a ℓ w) :=
      mul_le_mul_of_nonneg_right hN measureReal_nonneg
    _ = 2 * w * ((N : ℝ) * volume.real (slab n a ℓ w)) := by ring
    _ ≤ 2 * w * (8 * volume.real (closedBall (0 : Vec) ℓ)) :=
      mul_le_mul_of_nonneg_left hpack (by positivity)
    _ = _ := by ring

theorem fraction_le_of_subset_slab {n : Vec} (hn : ‖n‖ = 1) {a ℓ w : ℝ}
    (hℓ : 0 < ℓ) (hw : 0 < w) {S : Set Vec} (hS : S ⊆ slab n a ℓ w) :
    fraction ℓ S ≤ 16 * w / ℓ := by
  have hmono : volume.real S ≤ volume.real (slab n a ℓ w) :=
    measureReal_mono hS (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)
  rw [fraction, div_le_div_iff₀ (volume_displacementBall_pos hℓ) hℓ, mul_comm]
  exact (mul_le_mul_of_nonneg_left hmono hℓ.le).trans (slab_volume_le hn a hℓ hw)

theorem fraction_mono {ℓ : ℝ} {S T : Set Vec} (h : S ⊆ T) (hT : T ⊆ closedBall (0 : Vec) ℓ) :
    fraction ℓ S ≤ fraction ℓ T :=
  div_le_div_of_nonneg_right
    (measureReal_mono h (measure_ne_top_of_subset hT measure_closedBall_lt_top.ne)) measureReal_nonneg

theorem fraction_biUnion_le {ι : Type*} {ℓ : ℝ} (I : Finset ι) (F : ι → Set Vec)
    (B : ℝ) (h : ∀ i ∈ I, fraction ℓ (F i) ≤ B) :
    fraction ℓ (⋃ i ∈ I, F i) ≤ I.card * B := by
  calc
    _ ≤ (∑ i ∈ I, volume.real (F i)) / volume.real (closedBall (0 : Vec) ℓ) :=
      div_le_div_of_nonneg_right (measureReal_biUnion_finset_le I F) measureReal_nonneg
    _ = ∑ i ∈ I, fraction ℓ (F i) := by rw [Finset.sum_div]; rfl
    _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum h
    _ = _ := by simp

private theorem finrank_line_le (ξ : Vec) : finrank ℝ (ℝ ∙ ξ) ≤ 1 := by
  by_cases h : ξ = 0
  · rw [h, span_zero_singleton, finrank_bot]
    exact Nat.zero_le _
  · exact (finrank_span_singleton h).le

/-- 同时垂直于一个至多一维的子空间和一个任意方向。 -/
theorem exists_unit_normal (K : Submodule ℝ Vec) (hK : finrank ℝ K ≤ 1) (ξ : Vec) :
    ∃ n : Vec, ‖n‖ = 1 ∧ n ∈ Kᗮ ∧ ⟪n, ξ⟫ = 0 := by
  let W := K ⊔ ℝ ∙ ξ
  have hW : finrank ℝ W ≤ 2 := by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq K (ℝ ∙ ξ)
    have hξ := finrank_line_le ξ
    unfold W
    omega
  have hne : Wᗮ ≠ ⊥ := by
    intro he
    have hd : finrank ℝ W + finrank ℝ Wᗮ = 3 :=
      W.finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
    rw [he, finrank_bot] at hd
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let n := ‖v‖⁻¹ • v
  have hn : n ∈ Wᗮ := Wᗮ.smul_mem _ hv
  refine ⟨n, ?_, fun u hu => hn u (mem_sup_left hu), ?_⟩
  · simpa using (norm_smul_inv_norm (𝕜 := ℝ) hv0)
  · exact (W.mem_orthogonal' n).mp hn ξ (mem_sup_right (mem_span_singleton_self ξ))

theorem inner_le_projection {g : Gamma} {n : Vec} (hn : ‖n‖ = 1) (hp : n ∈ normalPlane g)
    (z : Vec) : |⟪n, z⟫| ≤ ‖(normalPlane g).starProjection z‖ := by
  have hproj : ⟪n, (normalPlane g).starProjection z⟫ = ⟪n, z⟫ := by
    rw [normalPlane, starProjection_orthogonal_val, inner_sub_right,
      ((fixedSpace g).mem_orthogonal' n).mp hp _ ((fixedSpace g).starProjection_apply_mem z),
      sub_zero]
  simpa only [hproj, hn, one_mul] using abs_real_inner_le_norm n ((normalPlane g).starProjection z)

/-- 允许整条直线上的任意两个纵向参数，无需关联二者的取值。 -/
def lineBad (x ξ z η : Vec) (ℓ d : ℝ) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧
    ∃ s t : ℝ, dist (x + s • ξ + y) (z + t • η) < d}

theorem lineBad_fraction (x ξ z η : Vec) {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) :
    fraction ℓ (lineBad x ξ z η ℓ d) ≤ 16 * d / ℓ := by
  obtain ⟨n, hn, hnη, hnξ⟩ := exists_unit_normal (ℝ ∙ η) (finrank_line_le η) ξ
  have he := mem_orthogonal_singleton_iff_inner_left.mp hnη
  apply fraction_le_of_subset_slab (a := ⟪n, x⟫ - ⟪n, z⟫) hn hℓ hd
  rintro y ⟨hy, s, t, h⟩
  refine ⟨hy, ?_⟩
  rw [dist_eq_norm] at h
  have hb := abs_real_inner_le_norm n (x + s • ξ + y - (z + t • η))
  rw [hn, one_mul, inner_sub_right, inner_add_right, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, he, hnξ, mul_zero, mul_zero,
    add_zero, add_zero, add_comm, add_sub_assoc] at hb
  exact hb.trans_lt h

def relativeBad (g : Gamma) (x ξ : Vec) (ℓ d : ℝ) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ s : ℝ, ‖displacement g (x + s • ξ + y)‖ < d}

theorem relativeBad_fraction :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Gamma), g ≠ 1 → ∀ (x ξ : Vec) (ℓ d : ℝ),
      0 < ℓ → 0 < d → fraction ℓ (relativeBad g x ξ ℓ d) ≤ C * d / ℓ := by
  obtain ⟨C, hC, hP⟩ := exists_uniform_inverse
  refine ⟨16 * C, by positivity, fun g hg x ξ ℓ d hℓ hd => ?_⟩
  obtain ⟨n, hn, hp, he⟩ := exists_unit_normal (fixedSpace g) (finrank_fixedSpace hg).le ξ
  rw [mul_assoc]
  apply fraction_le_of_subset_slab (a := ⟪n, x⟫) hn hℓ (mul_pos hC hd)
  rintro y ⟨hy, s, h⟩
  refine ⟨hy, ?_⟩
  have hb := (inner_le_projection (g := g) hn hp (x + s • ξ + y)).trans (hP g _)
  rw [inner_add_right, inner_add_right, real_inner_smul_right, he, mul_zero, add_zero,
    add_comm ⟪n, x⟫] at hb
  exact hb.trans_lt (mul_lt_mul_of_pos_left h hC)

/-- 理想路径只需属于这条直线，坏集已对全部时间同时取并。 -/
def orbitBad (x ξ : Vec) (ℓ d : ℝ) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ (s : ℝ) (g h : Gamma), g ≠ h ∧
    dist (rotate g (x + s • ξ + y)) (rotate h (x + s • ξ + y)) < d}

theorem orbitBad_fraction :
    ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : Vec) (ℓ d : ℝ), 0 < ℓ → 0 < d →
      fraction ℓ (orbitBad x ξ ℓ d) ≤ C * d / ℓ := by
  obtain ⟨C, hC, h⟩ := relativeBad_fraction
  refine ⟨23 * C, by positivity, fun x ξ ℓ d hℓ hd => ?_⟩
  let I := Finset.univ.erase (1 : Gamma)
  let F := fun g => relativeBad g x ξ ℓ d
  have hsub : orbitBad x ξ ℓ d ⊆ ⋃ g ∈ I, F g := by
    rintro y ⟨hy, s, g, k, hgk, hdist⟩
    rw [dist_rotate_rotate] at hdist
    exact mem_iUnion₂.mpr ⟨g⁻¹ * k, Finset.mem_erase.mpr
      ⟨mt inv_mul_eq_one.mp hgk, Finset.mem_univ _⟩, hy, s, hdist⟩
  have hI : I.card = 23 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_gamma]
  calc
    _ ≤ fraction ℓ (⋃ g ∈ I, F g) :=
      fraction_mono hsub (iUnion₂_subset fun _ _ _ hy => hy.1)
    _ ≤ I.card * (C * d / ℓ) := fraction_biUnion_le I F _ fun g hg =>
      h g (Finset.mem_erase.mp hg).1 x ξ ℓ d hℓ hd
    _ = _ := by rw [hI]; push_cast; ring

/-- 两个完整轨道只须检查 24 个相对方位。 -/
def otherOrbitBad (x ξ z η : Vec) (ℓ d : ℝ) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ (s t : ℝ) (g h : Gamma),
    dist (rotate g (x + s • ξ + y)) (rotate h (z + t • η)) < d}

theorem otherOrbitBad_fraction (x ξ z η : Vec) {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) :
    fraction ℓ (otherOrbitBad x ξ z η ℓ d) ≤ 384 * d / ℓ := by
  let F := fun g => lineBad x ξ (rotate g z) (rotate g η) ℓ d
  have hsub : otherOrbitBad x ξ z η ℓ d ⊆ ⋃ g ∈ Finset.univ, F g := by
    rintro y ⟨hy, s, t, g, h, hdist⟩
    refine mem_iUnion₂.mpr ⟨g⁻¹ * h, Finset.mem_univ _, hy, s, t, ?_⟩
    rw [← (rotate g).symm.isometry.dist_eq, LinearIsometryEquiv.symm_apply_apply] at hdist
    rw [← map_smul, ← map_add, rotate_mul, rotate_inv]
    exact hdist
  calc
    _ ≤ fraction ℓ (⋃ g ∈ Finset.univ, F g) :=
      fraction_mono hsub (iUnion₂_subset fun _ _ _ hy => hy.1)
    _ ≤ (Finset.univ : Finset Gamma).card * (16 * d / ℓ) :=
      fraction_biUnion_le _ F _ fun _ _ => lineBad_fraction _ _ _ _ hℓ hd
    _ = _ := by rw [Finset.card_univ, card_gamma]; push_cast; ring

theorem fraction_union_le (ℓ : ℝ) (S T : Set Vec) :
    fraction ℓ (S ∪ T) ≤ fraction ℓ S + fraction ℓ T := by
  unfold fraction
  rw [← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) measureReal_nonneg

theorem exists_outside_of_fraction_lt_one {ℓ : ℝ} (hℓ : 0 < ℓ) {S : Set Vec}
    (hS : S ⊆ closedBall (0 : Vec) ℓ) (h : fraction ℓ S < 1) :
    ∃ y ∈ closedBall (0 : Vec) ℓ, y ∉ S := by
  by_contra! hc
  have hb : closedBall (0 : Vec) ℓ ⊆ S := fun y hy => hc y hy
  have he : fraction ℓ (closedBall (0 : Vec) ℓ) = 1 :=
    div_self (volume_displacementBall_pos hℓ).ne'
  exact (not_le_of_gt h) (he ▸ fraction_mono hb hS)

/-- 逐个安放新轨道。S 可并入旧轨道等其他限制，且无需可测性假设。 -/
theorem exists_separated_translation :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (I : Finset ι) (x ξ : Vec) (z η : ι → Vec) (ℓ d : ℝ) (S : Set Vec),
      0 < ℓ → 0 < d → S ⊆ closedBall (0 : Vec) ℓ →
      fraction ℓ S + (C + 384 * I.card) * d / ℓ < 1 →
      ∃ y ∈ closedBall (0 : Vec) ℓ, y ∉ S ∧
        (∀ (s : ℝ) (g h : Gamma), g ≠ h →
          d ≤ dist (rotate g (x + s • ξ + y)) (rotate h (x + s • ξ + y))) ∧
        (∀ i ∈ I, ∀ (s t : ℝ) (g h : Gamma),
          d ≤ dist (rotate g (x + s • ξ + y)) (rotate h (z i + t • η i))) := by
  obtain ⟨C, hC, h⟩ := orbitBad_fraction
  refine ⟨C, hC, fun {_} I x ξ z η ℓ d S hℓ hd hS hsum => ?_⟩
  let F := fun i => otherOrbitBad x ξ (z i) (η i) ℓ d
  let T := S ∪ (orbitBad x ξ ℓ d ∪ ⋃ i ∈ I, F i)
  have hT : T ⊆ closedBall (0 : Vec) ℓ :=
    union_subset hS (union_subset (fun _ hy => hy.1)
      (iUnion₂_subset fun _ _ _ hy => hy.1))
  have hf : fraction ℓ T < 1 := by
    calc
      _ ≤ fraction ℓ S + fraction ℓ (orbitBad x ξ ℓ d ∪ ⋃ i ∈ I, F i) :=
        fraction_union_le _ _ _
      _ ≤ fraction ℓ S + (fraction ℓ (orbitBad x ξ ℓ d) + fraction ℓ (⋃ i ∈ I, F i)) :=
        add_le_add le_rfl (fraction_union_le _ _ _)
      _ ≤ fraction ℓ S + (C * d / ℓ + I.card * (384 * d / ℓ)) :=
        add_le_add le_rfl (add_le_add (h x ξ ℓ d hℓ hd)
          (fraction_biUnion_le I F _ fun _ _ => otherOrbitBad_fraction _ _ _ _ hℓ hd))
      _ = fraction ℓ S + (C + 384 * I.card) * d / ℓ := by ring
      _ < 1 := hsum
  obtain ⟨y, hy, he⟩ := exists_outside_of_fraction_lt_one hℓ hT hf
  refine ⟨y, hy, fun hmem => he (Or.inl hmem), ?_, ?_⟩
  · intro s g k hgk
    exact le_of_not_gt fun hlt => he (Or.inr (Or.inl ⟨hy, s, g, k, hgk, hlt⟩))
  · intro i hi s t g k
    exact le_of_not_gt fun hlt => he (Or.inr (Or.inr
      (mem_iUnion₂.mpr ⟨i, hi, hy, s, t, g, k, hlt⟩)))

/-- 两个中心的漂移误差直接从理想间距扣除。 -/
theorem separation_after_drift (g h : Gamma) {x x' y y' : Vec} {d e f : ℝ}
    (hx : dist x x' ≤ e) (hy : dist y y' ≤ f)
    (hd : d + e + f ≤ dist (rotate g x) (rotate h y)) :
    d ≤ dist (rotate g x') (rotate h y') := by
  have h₁ := dist_triangle (rotate g x) (rotate g x') (rotate h y)
  have h₂ := dist_triangle (rotate g x') (rotate h y') (rotate h y)
  rw [(rotate g).isometry.dist_eq] at h₁
  rw [(rotate h).isometry.dist_eq, dist_comm y' y] at h₂
  linarith
end CriticalNS.Rotations
