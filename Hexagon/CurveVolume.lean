module

public import Hexagon.Chart
public import Hexagon.RotationVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 环面上的曲线排除和轨道安放

l 是每个重标度空间单位对应的物理长度，ℓ 是重标度后的允许位移半径。
对旧中心的相对路径保留速度界与重叠窗口长度。新轨道之间另用直线薄板估计。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Rotations

open Chart MeasureTheory Metric Set
open scoped ENNReal

def scaledWrap (l : ℝ) (x : Vec) : Torus := wrap (l • x)

theorem scaledWrap_add (l : ℝ) (x y : Vec) :
    scaledWrap l (x + y) = scaledWrap l x + scaledWrap l y := by
  rw [scaledWrap, smul_add, wrap_add]
  rfl

theorem scaledWrap_rotate (l : ℝ) (g : Gamma) (x : Vec) :
    scaledWrap l (rotate g x) = act g (scaledWrap l x) := by
  rw [scaledWrap, ← map_smul]
  exact project_act g (l • x).ofLp

theorem flatDist_wrap_le (x y : Vec) : flatDist (wrap x) (wrap y) ≤ dist x y := by
  rw [← flatDist_sub _ _ (wrap y), sub_self, ← wrap_sub, dist_eq_norm, flatDist,
    EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ _
  rw [Pi.zero_apply, dist_zero_right]
  exact QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))

/-- 欧氏距离不超过半个周期时，包括等号，商映射保持距离。 -/
theorem flatDist_wrap_eq {x y : Vec} (h : dist x y ≤ 1 / 2) :
    flatDist (wrap x) (wrap y) = dist x y := by
  rw [dist_eq_norm] at h
  have he (i : Axis) : dist (wrap (x - y) i) ((0 : Torus) i) = ‖(x - y) i‖ := by
    rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
    exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by simpa using (Hill.coord_le (x - y) i).trans h)
  rw [← flatDist_sub _ _ (wrap y), sub_self, ← wrap_sub, dist_eq_norm, flatDist,
    EuclideanSpace.norm_eq]
  simp_rw [he]

theorem flatDist_scaledWrap_le {l : ℝ} (hl : 0 < l) (x y : Vec) :
    flatDist (scaledWrap l x) (scaledWrap l y) ≤ l * dist x y := by
  simpa only [scaledWrap, dist_smul₀, Real.norm_of_nonneg hl.le] using
    flatDist_wrap_le (l • x) (l • y)

theorem flatDist_scaledWrap_eq {l : ℝ} (hl : 0 < l) {x y : Vec}
    (h : l * dist x y ≤ 1 / 2) : flatDist (scaledWrap l x) (scaledWrap l y) = l * dist x y := by
  have hd : dist (l • x) (l • y) = l * dist x y := by
    rw [dist_smul₀, Real.norm_of_nonneg hl.le]
  exact (flatDist_wrap_eq (hd.trans_le h)).trans hd

theorem flatDist_scaledWrap_ball {l ℓ : ℝ} (hl : 0 < l) (hℓ : l * ℓ ≤ 1 / 4)
    {x y : Vec} (hx : x ∈ closedBall (0 : Vec) ℓ) (hy : y ∈ closedBall (0 : Vec) ℓ) :
    flatDist (scaledWrap l x) (scaledWrap l y) = l * dist x y := by
  apply flatDist_scaledWrap_eq hl
  rw [mem_closedBall, dist_zero_right] at hx hy
  rw [dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le x y).trans (add_le_add hx hy)) hl.le).trans
    (by linarith)

/-- 任意半径的环面球由半开代表立方体内的欧氏球给出。 -/
theorem flatBall_volume (q : Torus) (r : ℝ) :
    dx.real {z | flatDist z q ≤ r} = volume.real (closedBall (0 : Vec) r ∩ cube) := by
  have hmap : MeasurePreserving (fun z => z - q) dx dx := by
    unfold dx
    exact measurePreserving_sub_right _ _
  have he : {z | flatDist z q ≤ r} =
      (fun z => z - q) ⁻¹' (rep ⁻¹' closedBall (0 : Vec) r) := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, mem_closedBall, dist_zero_right, rep_dist]
  rw [he, hmap.measureReal_preimage
    ((measurableSet_closedBall.preimage rep_preserving.measurable).nullMeasurableSet),
    rep_preserving.measureReal_preimage measurableSet_closedBall.nullMeasurableSet,
    measureReal_restrict_apply measurableSet_closedBall]

theorem flatBall_volume_le (q : Torus) (r : ℝ) :
    dx.real {z | flatDist z q ≤ r} ≤ volume.real (closedBall (0 : Vec) r) := by
  rw [flatBall_volume]
  exact measureReal_mono inter_subset_left measure_closedBall_lt_top.ne

theorem flatBall_volume_eq (q : Torus) {r : ℝ} (hr : r < 1 / 2) :
    dx.real {z | flatDist z q ≤ r} = volume.real (closedBall (0 : Vec) r) := by
  rw [flatBall_volume, inter_eq_left.mpr]
  intro y hy
  rw [mem_closedBall, dist_zero_right] at hy
  exact cube_of_norm_lt (hy.trans_lt hr)

private theorem preimage_ball_smul {l : ℝ} (hl : 0 < l) (ℓ : ℝ) :
    (fun x : Vec => l • x) ⁻¹' closedBall (0 : Vec) (l * ℓ) = closedBall (0 : Vec) ℓ := by
  ext x
  simp only [mem_preimage, mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hl.le,
    mul_le_mul_iff_right₀ hl]

theorem fraction_smul {l : ℝ} (hl : 0 < l) (ℓ : ℝ) (S : Set Vec) :
    fraction ℓ ((fun x : Vec => l • x) ⁻¹' S) = fraction (l * ℓ) S := by
  have he (T : Set Vec) : volume.real ((fun x : Vec => l • x) ⁻¹' T) =
      (l ^ 3)⁻¹ * volume.real T := by
    rw [Measure.real_def, Measure.addHaar_preimage_smul volume hl.ne',
      finrank_euclideanSpace_fin, abs_of_pos (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [fraction, ← preimage_ball_smul hl ℓ, he, he, mul_div_mul_left _ _ (by positivity)]
  rfl

/-- 只要求允许位移球能放进单个基本区域。环面上目标集合可横跨坐标边界。 -/
theorem scaled_preimage_fraction_le {l ℓ : ℝ} (hl : 0 < l) (hsmall : l * ℓ < 1 / 2)
    {U : Set Torus} (hU : MeasurableSet U) :
    fraction ℓ (closedBall (0 : Vec) ℓ ∩ scaledWrap l ⁻¹' U) ≤
      dx.real U / volume.real (closedBall (0 : Vec) (l * ℓ)) := by
  have he : closedBall (0 : Vec) ℓ ∩ scaledWrap l ⁻¹' U =
      (fun x : Vec => l • x) ⁻¹' (closedBall (0 : Vec) (l * ℓ) ∩ wrap ⁻¹' U) := by
    rw [preimage_inter, preimage_ball_smul hl]
    rfl
  rw [he, fraction_smul hl, fraction, ← wrap_preserving.measureReal_preimage hU.nullMeasurableSet,
    measureReal_restrict_apply (hU.preimage wrap_preserving.measurable)]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  refine measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_right (by rw [cube_volume]; simp))
  rintro y ⟨hy, hy'⟩
  rw [mem_closedBall, dist_zero_right] at hy
  exact ⟨hy', cube_of_norm_lt (hy.trans_lt hsmall)⟩

theorem scaled_ball_fraction_le {l ℓ r : ℝ} (hl : 0 < l) (hℓ : 0 < ℓ)
    (hsmall : l * ℓ < 1 / 2) (hr : 0 ≤ r) (q : Torus) :
    fraction ℓ (closedBall (0 : Vec) ℓ ∩ {y | flatDist (scaledWrap l y) q ≤ l * r}) ≤
      r ^ 3 / ℓ ^ 3 := by
  have hU : MeasurableSet {z | flatDist z q ≤ l * r} :=
    (isClosed_le (continuous_flatDist _) continuous_const).measurableSet
  refine (scaled_preimage_fraction_le hl hsmall hU).trans ?_
  refine (div_le_div_of_nonneg_right (flatBall_volume_le q _) measureReal_nonneg).trans ?_
  have hv : 0 < volume.real (ball (0 : Vec) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  rw [Measure.addHaar_real_closedBall volume _ (mul_nonneg hl.le hr),
    Measure.addHaar_real_closedBall volume _ (mul_pos hl hℓ).le, finrank_euclideanSpace_fin,
    mul_div_mul_right _ _ hv.ne', mul_pow, mul_pow, mul_div_mul_left _ _ (by positivity)]

/-- 对重叠时间窗用半径 δ 的路径网格。端点和零速度均计入。 -/
def curveCount (K a b δ : ℝ) : ℕ := ⌊K * (b - a) / (2 * δ)⌋₊ + 1

theorem interval_cover {K a b δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ q : ℕ → ℝ, ∀ t ∈ Icc a b, ∃ i ∈ Finset.range (curveCount K a b δ),
      q i ∈ Icc a b ∧ K * |t - q i| ≤ δ := by
  let q := fun i : ℕ => min b (a + (2 * i + 1) * δ / K)
  refine ⟨q, fun t ht => ?_⟩
  let i := ⌊K * (t - a) / (2 * δ)⌋₊
  have hi : i < curveCount K a b δ :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK) (by positivity)))
  refine ⟨i, Finset.mem_range.mpr hi, ⟨le_min (ht.1.trans ht.2)
    (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩, ?_⟩
  rcases hK.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hδ.le
  have hlo : (i : ℝ) * (2 * δ) ≤ K * (t - a) :=
    (le_div_iff₀ (by positivity)).mp
      (Nat.floor_le (div_nonneg (mul_nonneg hK (sub_nonneg.mpr ht.1)) (by positivity)))
  have hhi : K * (t - a) < ((i : ℝ) + 1) * (2 * δ) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hmid : K * ((2 * i + 1) * δ / K) = (2 * i + 1) * δ :=
    mul_div_cancel₀ _ h.ne'
  have hq := mul_le_mul_of_nonneg_left (min_le_right b (a + (2 * i + 1) * δ / K)) hK
  rw [← abs_of_nonneg hK, ← abs_mul, abs_le]
  constructor
  · unfold q
    linarith
  · unfold q
    rcases min_choice b (a + (2 * i + 1) * δ / K) with he | he
    · rw [he]
      exact (mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr ht.2)).trans hδ.le
    · rw [he]
      linarith

/-- K 是重标度空间内的速度界，物理距离乘上尺度 l。 -/
def TorusLipschitzOn (l K : ℝ) (I : Set ℝ) (P : ℝ → Torus) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, flatDist (P s) (P t) ≤ l * K * |s - t|

def curveBad (l ℓ d a b : ℝ) (P : ℝ → Torus) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ t ∈ Icc a b, flatDist (scaledWrap l y) (P t) < l * d}

theorem curveBad_fraction_grid {l ℓ d K a b δ : ℝ} {P : ℝ → Torus}
    (hl : 0 < l) (hℓ : 0 < ℓ) (hsmall : l * ℓ < 1 / 2) (hd : 0 < d) (hK : 0 ≤ K)
    (hP : TorusLipschitzOn l K (Icc a b) P) (hδ : 0 < δ) :
    fraction ℓ (curveBad l ℓ d a b P) ≤
      curveCount K a b δ * ((d + δ) ^ 3 / ℓ ^ 3) := by
  obtain ⟨q, hq⟩ := interval_cover (a := a) (b := b) hK hδ
  let I := Finset.range (curveCount K a b δ)
  let F (i : ℕ) := closedBall (0 : Vec) ℓ ∩
    {y | flatDist (scaledWrap l y) (P (q i)) ≤ l * (d + δ)}
  have hsub : curveBad l ℓ d a b P ⊆ ⋃ i ∈ I, F i := by
    rintro y ⟨hy, t, ht, hdist⟩
    obtain ⟨i, hi, hqi, her⟩ := hq t ht
    refine mem_iUnion₂.mpr ⟨i, hi, hy, ?_⟩
    have hstep : flatDist (P t) (P (q i)) ≤ l * δ :=
      (hP t ht _ hqi).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left her hl.le)
    rw [mem_ofPred_eq, mul_add]
    exact (flatDist_triangle _ (P t) _).trans (add_le_add hdist.le hstep)
  calc
    _ ≤ fraction ℓ (⋃ i ∈ I, F i) :=
      fraction_mono hsub (iUnion₂_subset fun _ _ _ hy => hy.1)
    _ ≤ I.card * ((d + δ) ^ 3 / ℓ ^ 3) :=
      fraction_biUnion_le I F _ fun i _ =>
        scaled_ball_fraction_le hl hℓ hsmall (add_pos hd hδ).le (P (q i))
    _ = _ := by rw [Finset.card_range]

/-- 取 δ = d/2，此时 d² 项的系数为 27K(b − a)/8。 -/
theorem curveBad_fraction {l ℓ d K a b : ℝ} {P : ℝ → Torus}
    (hl : 0 < l) (hℓ : 0 < ℓ) (hsmall : l * ℓ < 1 / 2) (hd : 0 < d) (hK : 0 ≤ K)
    (hab : a ≤ b) (hP : TorusLipschitzOn l K (Icc a b) P) :
    fraction ℓ (curveBad l ℓ d a b P) ≤ 27 / 8 * d ^ 2 * (K * (b - a) + d) / ℓ ^ 3 := by
  refine (curveBad_fraction_grid hl hℓ hsmall hd hK hP (half_pos hd)).trans ?_
  have hc : (curveCount K a b (d / 2) : ℝ) ≤ K * (b - a) / d + 1 := by
    rw [curveCount, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (div_nonneg (mul_nonneg hK (sub_nonneg.mpr hab)) hd.le)) le_rfl
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (d + d / 2) ^ 3 / ℓ ^ 3)).trans ?_
  apply le_of_eq
  field_simp
  ring


theorem flatDist_sub_le (x y u v : Torus) :
    flatDist (x - u) (y - v) ≤ flatDist x y + flatDist u v := by
  have h : flatDist (y - u) (y - v) = flatDist u v := by
    simp only [flatDist, Pi.sub_apply, dist_sub_left]
  simpa only [flatDist_sub, h] using flatDist_triangle (x - u) (y - u) (y - v)

theorem torusLipschitzOn_scaledWrap {l K : ℝ} (hl : 0 < l) {I : Set ℝ} {X : ℝ → Vec}
    (hX : ∀ s ∈ I, ∀ t ∈ I, dist (X s) (X t) ≤ K * |s - t|) :
    TorusLipschitzOn l K I (fun t => scaledWrap l (X t)) := by
  intro s hs t ht
  rw [mul_assoc]
  exact (flatDist_scaledWrap_le hl _ _).trans (mul_le_mul_of_nonneg_left (hX s hs t ht) hl.le)

/-- 一个旧轨道与待安放的新轨道，只需跟踪每个相对旋转的中心差。 -/
def offset (l : ℝ) (g : Gamma) (X : ℝ → Vec) (Y : ℝ → Torus) (t : ℝ) : Torus :=
  act g (Y t) - scaledWrap l (X t)

theorem offset_distance (l : ℝ) (g h : Gamma) (X : ℝ → Vec) (Y : ℝ → Torus)
    (t : ℝ) (y : Vec) :
    flatDist (scaledWrap l (rotate g (X t + y))) (act h (Y t)) =
      flatDist (scaledWrap l y) (offset l (g⁻¹ * h) X Y t) := by
  rw [scaledWrap_rotate, ← flatDist_act g⁻¹, act_inv_act, ← act_mul, scaledWrap_add, offset,
    ← flatDist_sub _ _ (scaledWrap l (X t)), add_sub_cancel_left]

theorem offset_lipschitz {l Knew Kold : ℝ} {I : Set ℝ} {X : ℝ → Vec} {Y : ℝ → Torus}
    (hl : 0 < l) (hX : ∀ s ∈ I, ∀ t ∈ I, dist (X s) (X t) ≤ Knew * |s - t|)
    (hY : TorusLipschitzOn l Kold I Y) (g : Gamma) :
    TorusLipschitzOn l (Knew + Kold) I (offset l g X Y) := by
  intro s hs t ht
  unfold offset
  refine (flatDist_sub_le _ _ _ _).trans ?_
  rw [flatDist_act, mul_add, add_mul, add_comm (l * Knew * |s - t|)]
  exact add_le_add (hY s hs t ht) (torusLipschitzOn_scaledWrap hl hX s hs t ht)

/-- Y 的值直接在环面上给出，跨越基本区域边界时无需另作分类。 -/
def oldOrbitBad (l ℓ d a b : ℝ) (X : ℝ → Vec) (Y : ℝ → Torus) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ t ∈ Icc a b, ∃ g h : Gamma,
    flatDist (scaledWrap l (rotate g (X t + y))) (act h (Y t)) < l * d}

theorem oldOrbitBad_subset (l ℓ d a b : ℝ) (X : ℝ → Vec) (Y : ℝ → Torus) :
    oldOrbitBad l ℓ d a b X Y ⊆
      ⋃ g ∈ Finset.univ, curveBad l ℓ d a b (offset l g X Y) := by
  rintro y ⟨hy, t, ht, g, h, hdist⟩
  rw [offset_distance] at hdist
  exact mem_iUnion₂.mpr ⟨g⁻¹ * h, Finset.mem_univ _, hy, t, ht, hdist⟩

theorem oldOrbitBad_fraction_grid {l ℓ d a b Knew Kold δ : ℝ}
    {X : ℝ → Vec} {Y : ℝ → Torus} (hl : 0 < l) (hℓ : 0 < ℓ)
    (hsmall : l * ℓ < 1 / 2) (hd : 0 < d) (hK : 0 ≤ Knew + Kold)
    (hX : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (X s) (X t) ≤ Knew * |s - t|)
    (hY : TorusLipschitzOn l Kold (Icc a b) Y) (hδ : 0 < δ) :
    fraction ℓ (oldOrbitBad l ℓ d a b X Y) ≤
      24 * (curveCount (Knew + Kold) a b δ * ((d + δ) ^ 3 / ℓ ^ 3)) := by
  refine (fraction_mono (oldOrbitBad_subset _ _ _ _ _ _ _)
    (iUnion₂_subset fun _ _ _ hy => hy.1)).trans ?_
  have h := fraction_biUnion_le Finset.univ (fun g => curveBad l ℓ d a b (offset l g X Y)) _
    fun g _ => curveBad_fraction_grid hl hℓ hsmall hd hK (offset_lipschitz hl hX hY g) hδ
  simpa only [Finset.card_univ, card_gamma, Nat.cast_ofNat] using h

theorem oldOrbitBad_fraction {l ℓ d a b Knew Kold : ℝ}
    {X : ℝ → Vec} {Y : ℝ → Torus} (hl : 0 < l) (hℓ : 0 < ℓ)
    (hsmall : l * ℓ < 1 / 2) (hd : 0 < d) (hK : 0 ≤ Knew + Kold)
    (hab : a ≤ b)
    (hX : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (X s) (X t) ≤ Knew * |s - t|)
    (hY : TorusLipschitzOn l Kold (Icc a b) Y) :
    fraction ℓ (oldOrbitBad l ℓ d a b X Y) ≤
      81 * d ^ 2 * ((Knew + Kold) * (b - a) + d) / ℓ ^ 3 := by
  refine (fraction_mono (oldOrbitBad_subset _ _ _ _ _ _ _)
    (iUnion₂_subset fun _ _ _ hy => hy.1)).trans ?_
  refine (fraction_biUnion_le Finset.univ _ _ (fun g _ =>
    curveBad_fraction hl hℓ hsmall hd hK hab (offset_lipschitz hl hX hY g))).trans ?_
  rw [Finset.card_univ, card_gamma]
  push_cast
  exact le_of_eq (by ring)

theorem fraction_biUnion_sum_le {ι : Type*} {ℓ : ℝ} (I : Finset ι) (F : ι → Set Vec)
    (B : ι → ℝ) (h : ∀ i ∈ I, fraction ℓ (F i) ≤ B i) :
    fraction ℓ (⋃ i ∈ I, F i) ≤ ∑ i ∈ I, B i := by
  calc
    _ ≤ (∑ i ∈ I, volume.real (F i)) / volume.real (closedBall (0 : Vec) ℓ) :=
      div_le_div_of_nonneg_right (measureReal_biUnion_finset_le I F) measureReal_nonneg
    _ = ∑ i ∈ I, fraction ℓ (F i) := by rw [Finset.sum_div]; rfl
    _ ≤ _ := Finset.sum_le_sum h

theorem flatDist_rotated_eq {l : ℝ} (hl : 0 < l) (g h : Gamma) {x z : Vec}
    (hx : l * ‖x‖ ≤ 1 / 4) (hz : l * ‖z‖ ≤ 1 / 4) :
    flatDist (act g (scaledWrap l x)) (act h (scaledWrap l z)) =
      l * dist (rotate g x) (rotate h z) := by
  rw [← scaledWrap_rotate, ← scaledWrap_rotate]
  apply flatDist_scaledWrap_eq hl
  rw [dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hl.le).trans ?_
  rw [(rotate g).norm_map, (rotate h).norm_map]
  linarith

/-- 同一轨道内的不同旋转副本，距离以单位环面计。 -/
def SelfApart (D : ℝ) (T : Set ℝ) (P : ℝ → Torus) : Prop :=
  ∀ t ∈ T, ∀ g h : Gamma, g ≠ h → D ≤ flatDist (act g (P t)) (act h (P t))

/-- 两个轨道之间的全部相对方位。 -/
def OrbitApart (D : ℝ) (T : Set ℝ) (P Q : ℝ → Torus) : Prop :=
  ∀ t ∈ T, ∀ g h : Gamma, D ≤ flatDist (act g (P t)) (act h (Q t))

theorem flatDist_after_drift {D d e f : ℝ} {p q p' q' : Torus}
    (h : D ≤ flatDist p q) (hp : flatDist p p' ≤ e) (hq : flatDist q q' ≤ f)
    (hgap : d + e + f ≤ D) : d ≤ flatDist p' q' := by
  have h₁ := flatDist_triangle p p' q
  have h₂ := flatDist_triangle p' q' q
  rw [flatDist_comm q' q] at h₂
  linarith

theorem SelfApart.after_drift {D d e : ℝ} {T : Set ℝ} {P P' : ℝ → Torus}
    (h : SelfApart D T P) (hp : ∀ t ∈ T, flatDist (P t) (P' t) ≤ e)
    (hgap : d + e + e ≤ D) : SelfApart d T P' := by
  intro t ht g k hgk
  apply flatDist_after_drift (h t ht g k hgk) _ _ hgap <;> rw [flatDist_act] <;> exact hp t ht

theorem OrbitApart.after_drift {D d e f : ℝ} {T : Set ℝ} {P Q P' Q' : ℝ → Torus}
    (h : OrbitApart D T P Q) (hp : ∀ t ∈ T, flatDist (P t) (P' t) ≤ e)
    (hq : ∀ t ∈ T, flatDist (Q t) (Q' t) ≤ f) (hgap : d + e + f ≤ D) :
    OrbitApart d T P' Q' := by
  intro t ht g k
  apply flatDist_after_drift (h t ht g k) _ _ hgap
  · rw [flatDist_act]
    exact hp t ht
  · rw [flatDist_act]
    exact hq t ht

theorem OrbitApart.after_single_drift {D d e : ℝ} {T : Set ℝ} {P Q P' : ℝ → Torus}
    (h : OrbitApart D T P Q) (hp : ∀ t ∈ T, flatDist (P t) (P' t) ≤ e)
    (hgap : d + e ≤ D) : OrbitApart d T P' Q :=
  h.after_drift hp (fun _ _ => (flatDist_self _).le) (by simpa using hgap)

/-- 只限定路径像在一条直线内，允许时间参数任意。 -/
def StraightOn (X : ℝ → Vec) (T : Set ℝ) : Prop :=
  ∃ x ξ : Vec, ∀ t ∈ T, ∃ s : ℝ, X t = x + s • ξ

/-- 每个旧轨道保留自己的重叠区间与速度界，旧轨道和新轨道可取不同间距。
I 编号已经安放的新轨道，J 编号需要回避的旧轨道。 -/
theorem exists_torus_placement :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : Type*} (I : Finset ι) (J : Finset κ)
      (T : Set ℝ) (U : ι → Set ℝ) (X : ℝ → Vec) (Z : ι → ℝ → Vec) (Y : κ → ℝ → Torus)
      (a b Knew Kold : κ → ℝ) (l ℓ dnew dold : ℝ),
      0 < l → 0 < ℓ → l * ℓ < 1 / 2 → 0 < dnew → 0 < dold →
      StraightOn X T → (∀ i ∈ I, StraightOn (Z i) (T ∩ U i)) →
      (∀ t ∈ T, l * (‖X t‖ + ℓ) ≤ 1 / 4) →
      (∀ i ∈ I, ∀ t ∈ T ∩ U i, l * ‖Z i t‖ ≤ 1 / 4) →
      (∀ j ∈ J, a j ≤ b j) → (∀ j ∈ J, 0 ≤ Knew j + Kold j) →
      (∀ j ∈ J, ∀ s ∈ Icc (a j) (b j), ∀ t ∈ Icc (a j) (b j),
        dist (X s) (X t) ≤ Knew j * |s - t|) →
      (∀ j ∈ J, TorusLipschitzOn l (Kold j) (Icc (a j) (b j)) (Y j)) →
      (∑ j ∈ J, 81 * dold ^ 2 * ((Knew j + Kold j) * (b j - a j) + dold) / ℓ ^ 3) +
        (C + 384 * I.card) * dnew / ℓ < 1 →
      ∃ y ∈ closedBall (0 : Vec) ℓ,
        SelfApart (l * dnew) T (fun t => scaledWrap l (X t + y)) ∧
        (∀ i ∈ I, OrbitApart (l * dnew) (T ∩ U i)
          (fun t => scaledWrap l (X t + y)) (fun t => scaledWrap l (Z i t))) ∧
        (∀ j ∈ J, OrbitApart (l * dold) (Icc (a j) (b j))
          (fun t => scaledWrap l (X t + y)) (Y j)) := by
  obtain ⟨C, hC, chooseTranslation⟩ := exists_separated_translation
  refine ⟨C, hC, ?_⟩
  intro ι κ I J T U X Z Y a b Knew Kold l ℓ dnew dold hl hℓ hsmall hnew hold
    hline hlines hX hZ hab hK hspeed hY hsum
  obtain ⟨x, ξ, hx⟩ := hline
  unfold StraightOn at hlines
  choose! z η hz using hlines
  let F (j : κ) := oldOrbitBad l ℓ dold (a j) (b j) X (Y j)
  let S := ⋃ j ∈ J, F j
  have hS : S ⊆ closedBall (0 : Vec) ℓ := iUnion₂_subset fun _ _ _ hy => hy.1
  have hfrac : fraction ℓ S + (C + 384 * I.card) * dnew / ℓ < 1 := by
    refine lt_of_le_of_lt (add_le_add ?_ le_rfl) hsum
    exact fraction_biUnion_sum_le J F _ fun j hj =>
      oldOrbitBad_fraction hl hℓ hsmall hold (hK j hj) (hab j hj) (hspeed j hj) (hY j hj)
  obtain ⟨y, hy, hyS, hself, hother⟩ :=
    chooseTranslation I x ξ z η ℓ dnew S hℓ hnew hS hfrac
  have hyX (t : ℝ) (ht : t ∈ T) : l * ‖X t + y‖ ≤ 1 / 4 := by
    rw [mem_closedBall, dist_zero_right] at hy
    exact (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add le_rfl hy)) hl.le).trans (hX t ht)
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · intro t ht g h hgh
    obtain ⟨s, hs⟩ := hx t ht
    rw [flatDist_rotated_eq hl g h (hyX t ht) (hyX t ht), hs]
    exact mul_le_mul_of_nonneg_left (hself s g h hgh) hl.le
  · intro i hi t ht g h
    obtain ⟨s, hs⟩ := hx t ht.1
    obtain ⟨r, hr⟩ := hz i hi t ht
    rw [flatDist_rotated_eq hl g h (hyX t ht.1) (hZ i hi t ht), hs, hr]
    exact mul_le_mul_of_nonneg_left (hother i hi s r g h) hl.le
  · intro j hj t ht g h
    rw [← scaledWrap_rotate]
    exact le_of_not_gt fun hbad => hyS (mem_iUnion₂.mpr ⟨j, hj, hy, t, ht, g, h, hbad⟩)

end Hexagon.Rotations
