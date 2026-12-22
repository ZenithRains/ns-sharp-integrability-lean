module

public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Foundation.VectorCalculus
public import CriticalNS.Transport.DampedJets
public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.BogovskiiOperator
public import CriticalNS.Vortex.DirectionEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tube Curve Volumes, Periodic Hill Orbits, and Disjoint Orbit Placement

Monograph chapter `CriticalNS.Vortex.OrbitGeometry` consolidating 7 topological layer sections.
-/

public section
noncomputable section

section Shard_CurveVolume

/-!
# Curve Exclusion and Orbit Placement on the Torus

Here l is the physical length per rescaled spatial unit and ℓ is the rescaled
radius of admissible translations. Relative paths against old centers retain the
velocity bound and overlap-window length, while new orbits are separated by the
rectilinear slab estimate.
-/

namespace CriticalNS.Rotations

open Chart MeasureTheory Metric Set
open scoped ENNReal

@[expose] def scaledWrap (l : ℝ) (x : Vec) : Torus := wrap (l • x)

theorem scaledWrap_add (l : ℝ) (x y : Vec) :
    scaledWrap l (x + y) = scaledWrap l x + scaledWrap l y := by
  rw [scaledWrap, smul_add, wrap_add]
  rfl

theorem scaledWrap_rotate (l : ℝ) (g : Gamma) (x : Vec) :
    scaledWrap l (rotate g x) = act g (scaledWrap l x) := by
  rw [scaledWrap, ← map_smul]
  exact project_act g (l • x).ofLp

/-! The quotient map preserves distances up to half a period, including equality. -/
private theorem flatDist_wrap_eq {x y : Vec} (h : dist x y ≤ 1 / 2) :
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

private theorem flatDist_scaledWrap_eq {l : ℝ} (hl : 0 < l) {x y : Vec}
    (h : l * dist x y ≤ 1 / 2) : flatDist (scaledWrap l x) (scaledWrap l y) = l * dist x y := by
  have hd : dist (l • x) (l • y) = l * dist x y := by
    rw [dist_smul₀, Real.norm_of_nonneg hl.le]
  exact (flatDist_wrap_eq (hd.trans_le h)).trans hd

private theorem flatDist_scaledWrap_ball {l ℓ : ℝ} (hl : 0 < l) (hℓ : l * ℓ ≤ 1 / 4)
    {x y : Vec} (hx : x ∈ closedBall (0 : Vec) ℓ) (hy : y ∈ closedBall (0 : Vec) ℓ) :
    flatDist (scaledWrap l x) (scaledWrap l y) = l * dist x y := by
  apply flatDist_scaledWrap_eq hl
  rw [mem_closedBall, dist_zero_right] at hx hy
  rw [dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le x y).trans (add_le_add hx hy)) hl.le).trans
    (by linarith)

/-- A torus ball of arbitrary radius is given by a Euclidean ball inside the half-open fundamental cube. -/
private theorem flatBall_volume (q : Torus) (r : ℝ) :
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

private theorem flatBall_volume_le (q : Torus) (r : ℝ) :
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

private theorem fraction_smul {l : ℝ} (hl : 0 < l) (ℓ : ℝ) (S : Set Vec) :
    fraction ℓ ((fun x : Vec => l • x) ⁻¹' S) = fraction (l * ℓ) S := by
  have he (T : Set Vec) : volume.real ((fun x : Vec => l • x) ⁻¹' T) =
      (l ^ 3)⁻¹ * volume.real T := by
    rw [Measure.real_def, Measure.addHaar_preimage_smul volume hl.ne',
      finrank_euclideanSpace_fin, abs_of_pos (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [fraction, ← preimage_ball_smul hl ℓ, he, he, mul_div_mul_left _ _ (by positivity)]
  rfl

/-- Requires only that the ball of admissible translations fit inside a single fundamental domain; target sets on the torus may cross coordinate boundaries. -/
private theorem scaled_preimage_fraction_le {l ℓ : ℝ} (hl : 0 < l) (hsmall : l * ℓ < 1 / 2)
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

private theorem scaled_ball_fraction_le {l ℓ r : ℝ} (hl : 0 < l) (hℓ : 0 < ℓ)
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

/-- Path net of radius δ on the overlap time window, accounting for endpoints and zero velocity. -/
@[expose] def curveCount (K a b δ : ℝ) : ℕ := ⌊K * (b - a) / (2 * δ)⌋₊ + 1

private theorem interval_cover {K a b δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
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

/-- Here K is the velocity bound in rescaled space, with physical distances multiplied by the scale l. -/
@[expose] def TorusLipschitzOn (l K : ℝ) (I : Set ℝ) (P : ℝ → Torus) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, flatDist (P s) (P t) ≤ l * K * |s - t|

@[expose] def curveBad (l ℓ d a b : ℝ) (P : ℝ → Torus) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ t ∈ Icc a b, flatDist (scaledWrap l y) (P t) < l * d}

private theorem curveBad_fraction_grid {l ℓ d K a b δ : ℝ} {P : ℝ → Torus}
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

/-- Taking δ = d/2 gives coefficient 27K(b − a)/8 for the d² term. -/
private theorem curveBad_fraction {l ℓ d K a b : ℝ} {P : ℝ → Torus}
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


private theorem flatDist_sub_le (x y u v : Torus) :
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

/-- For one old orbit and one new orbit to be placed, it suffices to track the center offset for each relative rotation. -/
@[expose] def offset (l : ℝ) (g : Gamma) (X : ℝ → Vec) (Y : ℝ → Torus) (t : ℝ) : Torus :=
  act g (Y t) - scaledWrap l (X t)

private theorem offset_distance (l : ℝ) (g h : Gamma) (X : ℝ → Vec) (Y : ℝ → Torus)
    (t : ℝ) (y : Vec) :
    flatDist (scaledWrap l (rotate g (X t + y))) (act h (Y t)) =
      flatDist (scaledWrap l y) (offset l (g⁻¹ * h) X Y t) := by
  rw [scaledWrap_rotate, ← flatDist_act g⁻¹, act_inv_act, ← act_mul, scaledWrap_add, offset,
    ← flatDist_sub _ _ (scaledWrap l (X t)), add_sub_cancel_left]

private theorem offset_lipschitz {l Knew Kold : ℝ} {I : Set ℝ} {X : ℝ → Vec} {Y : ℝ → Torus}
    (hl : 0 < l) (hX : ∀ s ∈ I, ∀ t ∈ I, dist (X s) (X t) ≤ Knew * |s - t|)
    (hY : TorusLipschitzOn l Kold I Y) (g : Gamma) :
    TorusLipschitzOn l (Knew + Kold) I (offset l g X Y) := by
  intro s hs t ht
  unfold offset
  refine (flatDist_sub_le _ _ _ _).trans ?_
  rw [flatDist_act, mul_add, add_mul, add_comm (l * Knew * |s - t|)]
  exact add_le_add (hY s hs t ht) (torusLipschitzOn_scaledWrap hl hX s hs t ht)

/-- Since Y takes values directly on the torus, no case split is needed when crossing fundamental-domain boundaries. -/
@[expose] def priorOrbitBad (l ℓ d a b : ℝ) (X : ℝ → Vec) (Y : ℝ → Torus) : Set Vec :=
  {y | y ∈ closedBall (0 : Vec) ℓ ∧ ∃ t ∈ Icc a b, ∃ g h : Gamma,
    flatDist (scaledWrap l (rotate g (X t + y))) (act h (Y t)) < l * d}

private theorem priorOrbitBad_subset (l ℓ d a b : ℝ) (X : ℝ → Vec) (Y : ℝ → Torus) :
    priorOrbitBad l ℓ d a b X Y ⊆
      ⋃ g ∈ Finset.univ, curveBad l ℓ d a b (offset l g X Y) := by
  rintro y ⟨hy, t, ht, g, h, hdist⟩
  rw [offset_distance] at hdist
  exact mem_iUnion₂.mpr ⟨g⁻¹ * h, Finset.mem_univ _, hy, t, ht, hdist⟩

private theorem priorOrbitBad_fraction_grid {l ℓ d a b Knew Kold δ : ℝ}
    {X : ℝ → Vec} {Y : ℝ → Torus} (hl : 0 < l) (hℓ : 0 < ℓ)
    (hsmall : l * ℓ < 1 / 2) (hd : 0 < d) (hK : 0 ≤ Knew + Kold)
    (hX : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (X s) (X t) ≤ Knew * |s - t|)
    (hY : TorusLipschitzOn l Kold (Icc a b) Y) (hδ : 0 < δ) :
    fraction ℓ (priorOrbitBad l ℓ d a b X Y) ≤
      24 * (curveCount (Knew + Kold) a b δ * ((d + δ) ^ 3 / ℓ ^ 3)) := by
  refine (fraction_mono (priorOrbitBad_subset _ _ _ _ _ _ _)
    (iUnion₂_subset fun _ _ _ hy => hy.1)).trans ?_
  have h := fraction_biUnion_le Finset.univ (fun g => curveBad l ℓ d a b (offset l g X Y)) _
    fun g _ => curveBad_fraction_grid hl hℓ hsmall hd hK (offset_lipschitz hl hX hY g) hδ
  simpa only [Finset.card_univ, card_gamma, Nat.cast_ofNat] using h

private theorem priorOrbitBad_fraction {l ℓ d a b Knew Kold : ℝ}
    {X : ℝ → Vec} {Y : ℝ → Torus} (hl : 0 < l) (hℓ : 0 < ℓ)
    (hsmall : l * ℓ < 1 / 2) (hd : 0 < d) (hK : 0 ≤ Knew + Kold)
    (hab : a ≤ b)
    (hX : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (X s) (X t) ≤ Knew * |s - t|)
    (hY : TorusLipschitzOn l Kold (Icc a b) Y) :
    fraction ℓ (priorOrbitBad l ℓ d a b X Y) ≤
      81 * d ^ 2 * ((Knew + Kold) * (b - a) + d) / ℓ ^ 3 := by
  refine (fraction_mono (priorOrbitBad_subset _ _ _ _ _ _ _)
    (iUnion₂_subset fun _ _ _ hy => hy.1)).trans ?_
  refine (fraction_biUnion_le Finset.univ _ _ (fun g _ =>
    curveBad_fraction hl hℓ hsmall hd hK hab (offset_lipschitz hl hX hY g))).trans ?_
  rw [Finset.card_univ, card_gamma]
  push_cast
  exact le_of_eq (by ring)

private theorem fraction_biUnion_sum_le {ι : Type*} {ℓ : ℝ} (I : Finset ι) (F : ι → Set Vec)
    (B : ι → ℝ) (h : ∀ i ∈ I, fraction ℓ (F i) ≤ B i) :
    fraction ℓ (⋃ i ∈ I, F i) ≤ ∑ i ∈ I, B i := by
  calc
    _ ≤ (∑ i ∈ I, volume.real (F i)) / volume.real (closedBall (0 : Vec) ℓ) :=
      div_le_div_of_nonneg_right (measureReal_biUnion_finset_le I F) measureReal_nonneg
    _ = ∑ i ∈ I, fraction ℓ (F i) := by rw [Finset.sum_div]; rfl
    _ ≤ _ := Finset.sum_le_sum h

private theorem flatDist_rotated_eq {l : ℝ} (hl : 0 < l) (g h : Gamma) {x z : Vec}
    (hx : l * ‖x‖ ≤ 1 / 4) (hz : l * ‖z‖ ≤ 1 / 4) :
    flatDist (act g (scaledWrap l x)) (act h (scaledWrap l z)) =
      l * dist (rotate g x) (rotate h z) := by
  rw [← scaledWrap_rotate, ← scaledWrap_rotate]
  apply flatDist_scaledWrap_eq hl
  rw [dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hl.le).trans ?_
  rw [(rotate g).norm_map, (rotate h).norm_map]
  linarith

/-- Distinct rotated copies within the same orbit, with distance measured on the unit torus. -/
@[expose] def SelfApart (D : ℝ) (T : Set ℝ) (P : ℝ → Torus) : Prop :=
  ∀ t ∈ T, ∀ g h : Gamma, g ≠ h → D ≤ flatDist (act g (P t)) (act h (P t))

/-- All relative orientations between two orbits. -/
@[expose] def OrbitApart (D : ℝ) (T : Set ℝ) (P Q : ℝ → Torus) : Prop :=
  ∀ t ∈ T, ∀ g h : Gamma, D ≤ flatDist (act g (P t)) (act h (Q t))

private theorem flatDist_after_drift {D d e f : ℝ} {p q p' q' : Torus}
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

private theorem OrbitApart.after_single_drift {D d e : ℝ} {T : Set ℝ} {P Q P' : ℝ → Torus}
    (h : OrbitApart D T P Q) (hp : ∀ t ∈ T, flatDist (P t) (P' t) ≤ e)
    (hgap : d + e ≤ D) : OrbitApart d T P' Q :=
  h.after_drift hp (fun _ _ => (flatDist_self _).le) (by simpa using hgap)

/-- Constrains only the path image to lie on a line, allowing arbitrary time parameterization. -/
@[expose] def StraightOn (X : ℝ → Vec) (T : Set ℝ) : Prop :=
  ∃ x ξ : Vec, ∀ t ∈ T, ∃ s : ℝ, X t = x + s • ξ

/-- Each old orbit retains its own overlap interval and velocity bound, and
old and new orbits may have different separations. Here I indexes already-placed
new orbits and J indexes old orbits to be avoided. -/
private theorem exists_torus_placement :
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
  let F (j : κ) := priorOrbitBad l ℓ dold (a j) (b j) X (Y j)
  let S := ⋃ j ∈ J, F j
  have hS : S ⊆ closedBall (0 : Vec) ℓ := iUnion₂_subset fun _ _ _ hy => hy.1
  have hfrac : fraction ℓ S + (C + 384 * I.card) * dnew / ℓ < 1 := by
    refine lt_of_le_of_lt (add_le_add ?_ le_rfl) hsum
    exact fraction_biUnion_sum_le J F _ fun j hj =>
      priorOrbitBad_fraction hl hℓ hsmall hold (hK j hj) (hab j hj) (hspeed j hj) (hY j hj)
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

end CriticalNS.Rotations

end Shard_CurveVolume

section Shard_HillPeriodic

/-! Smoothed Hill input of physical period 1 and its mean-zero projection, where a is the physical radius Lr. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Chart Fourier

@[expose] def periodInput (a : ℝ) (K : Kernel) (ξ : Vec) : Slice := averaged a K (input ξ)
@[expose] def periodVelocity (a : ℝ) (K : Kernel) (ξ : Vec) : Slice := leray (periodInput a K ξ)
@[expose] def periodTensor (a : ℝ) (K : Kernel) (ξ : Vec) (i j : Axis) : Torus → ℝ :=
  averaged a K (fun y => V ξ y i * V ξ y j)
@[expose] def periodPressure (a : ℝ) (K : Kernel) (ξ : Vec) : Torus → ℝ := averaged a K (q ξ)
@[expose] def squareTensor (u : Slice) (i j : Axis) (x : Torus) : ℝ := u x i * u x j
@[expose] def periodError (a : ℝ) (K : Kernel) (ξ : Vec) (i j : Axis) :=
  squareTensor (periodVelocity a K ξ) i j - periodTensor a K ξ i j

variable {a : ℝ} {K : Kernel} {ξ : Vec}

theorem smooth_periodInput (ha : 0 < a) (hK : a*K.rOut < 1/2) (ξ : Vec) :
    SmoothSlice (periodInput a K ξ) :=
  (contDiff_piLp 2).mp (smooth_averaged ha hK (input_integrable ξ))

theorem smooth_periodVelocity (ha : 0 < a) (hK : a*K.rOut < 1/2) (ξ : Vec) :
    SmoothSlice (periodVelocity a K ξ) := smooth_leray (smooth_periodInput ha hK ξ)

theorem smooth_periodTensor (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (i j : Axis) :
    SmoothScalar (periodTensor a K ξ i j) := smooth_averaged ha hK (tensor_integrable hξ i j)

private theorem smooth_periodPressure (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    SmoothScalar (periodPressure a K ξ) := smooth_averaged ha hK (q_integrable hξ)

theorem periodVelocity_div (ha : 0 < a) (hK : a*K.rOut < 1/2) (ξ : Vec) :
    divergenceX (periodVelocity a K ξ) = 0 :=
  divergenceX_leray (smooth_periodInput ha hK ξ)

theorem integral_periodVelocity (ha : 0 < a) (hK : a*K.rOut < 1/2) (ξ : Vec) :
    (∫ x, periodVelocity a K ξ x ∂dx) = 0 :=
  integral_leray (smooth_periodInput ha hK ξ)

theorem integral_periodInput (ha : 0 < a) (K : Kernel) (ξ : Vec) :
    (∫ x, periodInput a K ξ x ∂dx) = a^3 • (2*Real.pi) • ξ := by
  rw [periodInput, integral_averaged ha K (input_integrable ξ), integral_input]

theorem integral_periodTensor (ha : 0 < a) (K : Kernel) (hξ : ‖ξ‖ = 1) (i j : Axis) :
    (∫ x, periodTensor a K ξ i j x ∂dx) =
      a^3 * (2*Real.pi*ξ i*ξ j + (2*Real.pi/7)*axis i j) := by
  rw [periodTensor, integral_averaged ha K (tensor_integrable hξ i j), integral_tensor hξ, smul_eq_mul]

private theorem integral_periodPressure (ha : 0 < a) (K : Kernel) (hξ : ‖ξ‖ = 1) :
    (∫ x, periodPressure a K ξ x ∂dx) = a^3 * (2*Real.pi/7) := by
  rw [periodPressure, integral_averaged ha K (q_integrable hξ), integral_q hξ, smul_eq_mul]

theorem periodInput_zero (ha : 0 < a) (K : Kernel) (ξ : Vec) {x : Torus}
    (hx : a * (1+K.rOut) ≤ flatDist x 0) : periodInput a K ξ x = 0 := by
  have hz (k : Index) : scaled a (average K (input ξ)) (rep x + lattice k) = 0 := by
    have hd := Rotations.flatDist_wrap_le (rep x + lattice k) 0
    rw [wrap_shift, wrap_rep, wrap_zero, dist_zero_right] at hd
    apply average_input_support
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, le_inv_mul_iff₀ ha]
    exact hx.trans hd
  unfold periodInput averaged period periodSum
  simp_rw [hz, tsum_zero]

private theorem periodVelocity_curlOff (ha : 0 < a) (hK : a*K.rOut < 1/2) (ξ : Vec) (c : Torus) :
    CurlOff {x | flatDist x c ≤ a * (1+K.rOut)} (fun x => periodVelocity a K ξ (x-c)) :=
  curlOff_leray_centered (smooth_periodInput ha hK ξ) (fun _ h => periodInput_zero ha K ξ h.le) c

theorem periodInput_on_cube (ha : 0 < a) (hK : a*(1+K.rOut) ≤ 1/2) (ξ : Vec) {x : Vec}
    (hx : x ∈ cube) :
    periodInput a K ξ (wrap x) = average K (input ξ) (a⁻¹ • x) := by
  rw [periodInput, averaged_wrap, periodSum, tsum_eq_single (0 : Index)]
  · simp [scaled]
  intro k hk
  have h : 1/2 ≤ ‖x + lattice k‖ := by
    by_contra! hn
    obtain ⟨j, _, hj⟩ := unique_representative x
    exact hk ((hj k (cube_of_norm_lt hn)).trans (hj 0 (by simpa)).symm)
  apply average_input_support
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, le_inv_mul_iff₀ ha]
  exact hK.trans h


end CriticalNS.Hill

end Shard_HillPeriodic

section Shard_OrbitPlacement

/-!
# Simultaneous Center Placement by Overlapping Windows for a Finite Orbit Family

New orbits are added sequentially, excluding only already-placed neighbors with
overlapping windows. Local hypotheses retain the velocity and window length of
each old orbit, yielding a sufficient condition depending only on local counts
and length upper bounds.
-/

namespace CriticalNS.Rotations

open Metric Set
open scoped Classical

variable {ι κ : Type*}

/-! Distinctly indexed orbits with intersecting windows. -/
@[expose] def neighbors (I : Finset ι) (T : ι → Set ℝ) (i : ι) : Finset ι :=
  I.filter fun k => k ≠ i ∧ (T i ∩ T k).Nonempty

private theorem mem_neighbors {I : Finset ι} {T : ι → Set ℝ} {i k : ι} :
    k ∈ neighbors I T i ↔ k ∈ I ∧ k ≠ i ∧ (T i ∩ T k).Nonempty :=
  Finset.mem_filter

/-- Here P is the single-choice predicate and R is the symmetric condition
across intersecting windows. If each window can avoid any subset of already
chosen neighbors, the entire family can be chosen simultaneously. -/
private theorem select_neighbors {V : Type*} [Nonempty V] (I : Finset ι) (T : ι → Set ℝ)
    (P : ι → V → Prop) (R : ι → V → ι → V → Prop)
    (hsymm : ∀ i v k w, R i v k w → R k w i v)
    (hstep : ∀ i ∈ I, ∀ A ⊆ neighbors I T i, ∀ f : ι → V, (∀ k ∈ A, P k (f k)) →
      ∃ v, P i v ∧ ∀ k ∈ A, R i v k (f k)) :
    ∃ f : ι → V, (∀ i ∈ I, P i (f i)) ∧
      ∀ i ∈ I, ∀ k ∈ I, i ≠ k → (T i ∩ T k).Nonempty → R i (f i) k (f k) := by
  suffices h : ∀ S ⊆ I, ∃ f : ι → V, (∀ i ∈ S, P i (f i)) ∧
      ∀ i ∈ S, ∀ k ∈ S, i ≠ k → (T i ∩ T k).Nonempty → R i (f i) k (f k) from
    h I (Finset.Subset.refl I)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
  | @insert i S hi ih =>
    intro hsub
    obtain ⟨hiI, hSI⟩ := Finset.insert_subset_iff.mp hsub
    obtain ⟨f, hf, hp⟩ := ih hSI
    have hA : neighbors S T i ⊆ neighbors I T i := Finset.filter_subset_filter _ hSI
    obtain ⟨v, hv, hpair⟩ := hstep i hiI _ hA f (fun k hk => hf k (mem_neighbors.mp hk).1)
    let f' := Function.update f i v
    have hfi : f' i = v := Function.update_self _ _ _
    have hfk (k : ι) (hk : k ∈ S) : f' k = f k :=
      Function.update_of_ne (fun he : k = i => hi (he ▸ hk)) _ _
    refine ⟨f', ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hfi]
        exact hv
      · rw [hfk k hk]
        exact hf k hk
    · intro j hj k hk hjk ht
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · have hk' := (Finset.mem_insert.mp hk).resolve_left hjk.symm
        rw [hfi, hfk k hk']
        exact hpair k (mem_neighbors.mpr ⟨hk', hjk.symm, ht⟩)
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hfk j hjs, hfi]
        exact hsymm _ _ _ _ (hpair j (mem_neighbors.mpr ⟨hjs, hjk, by rwa [inter_comm]⟩))
      · rw [hfk j hjs, hfk k hk]
        exact hp j hjs k hk hjk ht

/-- Upper bound on the volume fraction excluded for a single orbit to be placed, where m is the number of intersecting new neighbors. -/
@[expose] def placementCost (C m ℓ dnew dold : ℝ) (J : Finset κ) (a b Knew Kold : κ → ℝ) : ℝ :=
  (∑ j ∈ J, 81 * dold ^ 2 * ((Knew j + Kold j) * (b j - a j) + dold) / ℓ ^ 3) +
    (C + 384 * m) * dnew / ℓ

/-- Here H controls the relative path length, while mNew and mOld bound the two neighbor counts. -/
@[expose] def uniformCost (C mNew mOld H ℓ dnew dold : ℝ) : ℝ :=
  81 * mOld * dold ^ 2 * (H + dold) / ℓ ^ 3 + (C + 384 * mNew) * dnew / ℓ

private theorem placementCost_mono {C m m' ℓ dnew dold : ℝ}
    (J : Finset κ) (a b Knew Kold : κ → ℝ) (hℓ : 0 ≤ ℓ) (hd : 0 ≤ dnew) (hm : m ≤ m') :
    placementCost C m ℓ dnew dold J a b Knew Kold ≤
      placementCost C m' ℓ dnew dold J a b Knew Kold := by
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num))) hd) hℓ)

private theorem placementCost_le_uniform {C m mNew mOld H ℓ dnew dold : ℝ}
    {J : Finset κ} {a b Knew Kold : κ → ℝ} (hℓ : 0 ≤ ℓ) (hd : 0 ≤ dnew)
    (hH : 0 ≤ H + dold) (hnew : m ≤ mNew) (hold : (J.card : ℝ) ≤ mOld)
    (hlen : ∀ j ∈ J, (Knew j + Kold j) * (b j - a j) ≤ H) :
    placementCost C m ℓ dnew dold J a b Knew Kold ≤
      uniformCost C mNew mOld H ℓ dnew dold := by
  refine (placementCost_mono J a b Knew Kold hℓ hd hnew).trans ?_
  unfold placementCost uniformCost
  apply add_le_add _ le_rfl
  calc
    _ ≤ ∑ _j ∈ J, 81 * dold ^ 2 * (H + dold) / ℓ ^ 3 := by
      exact Finset.sum_le_sum fun j hj => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (hlen j hj) le_rfl) (by positivity)) (by positivity)
    _ = (J.card : ℝ) * (81 * dold ^ 2 * (H + dold) / ℓ ^ 3) := by simp
    _ ≤ mOld * (81 * dold ^ 2 * (H + dold) / ℓ ^ 3) :=
      mul_le_mul_of_nonneg_right hold (by positivity)
    _ = _ := by ring

theorem OrbitApart.symm {D : ℝ} {P Q : ℝ → Torus} {T : Set ℝ} (h : OrbitApart D T P Q) :
    OrbitApart D T Q P := by
  intro t ht g k
  rw [flatDist_comm]
  exact h t ht k g

theorem StraightOn.translate {X : ℝ → Vec} {T U : Set ℝ} (h : StraightOn X T)
    (y : Vec) (hU : U ⊆ T) : StraightOn (fun t => X t + y) U := by
  obtain ⟨x, ξ, hx⟩ := h
  refine ⟨x + y, ξ, fun t ht => ?_⟩
  obtain ⟨s, hs⟩ := hx t (hU ht)
  exact ⟨s, by dsimp only; rw [hs, add_right_comm]⟩

/-- Separation condition across all time windows, with all distances in physical scale. -/
@[expose] def FamilyApart (I : Finset ι) (J : ι → Finset κ) (T : ι → Set ℝ) (a b : ι → κ → ℝ)
    (Dnew Dold : ℝ) (P : ι → ℝ → Torus) (Y : κ → ℝ → Torus) : Prop :=
  (∀ i ∈ I, SelfApart Dnew (T i) (P i)) ∧
  (∀ i ∈ I, ∀ k ∈ I, i ≠ k → OrbitApart Dnew (T i ∩ T k) (P i) (P k)) ∧
  (∀ i ∈ I, ∀ j ∈ J i, OrbitApart Dold (Icc (a i j) (b i j)) (P i) (Y j))

/-- Drift error of each new center is at most e, subtracted once between new and old orbits and twice between two new orbits. -/
theorem FamilyApart.after_drift {I : Finset ι} {J : ι → Finset κ} {T : ι → Set ℝ}
    {a b : ι → κ → ℝ} {Dnew Dold dnew dold e : ℝ}
    {P P' : ι → ℝ → Torus} {Y : κ → ℝ → Torus}
    (h : FamilyApart I J T a b Dnew Dold P Y)
    (hwin : ∀ i ∈ I, ∀ j ∈ J i, Icc (a i j) (b i j) ⊆ T i)
    (herr : ∀ i ∈ I, ∀ t ∈ T i, flatDist (P i t) (P' i t) ≤ e)
    (hnew : dnew + e + e ≤ Dnew) (hold : dold + e ≤ Dold) :
    FamilyApart I J T a b dnew dold P' Y := by
  refine ⟨fun i hi => (h.1 i hi).after_drift (herr i hi) hnew, ?_, ?_⟩
  · intro i hi k hk hik
    exact (h.2.1 i hi k hk hik).after_drift (fun t ht => herr i hi t ht.1)
      (fun t ht => herr k hk t ht.2) hnew
  · intro i hi j hj
    exact (h.2.2 i hi j hj).after_single_drift
      (fun t ht => herr i hi t (hwin i hi j hj ht)) hold

/-- The translation of each new orbit is chosen once and used across the whole window; the smallness hypothesis involves only overlapping-window neighbors. -/
theorem exists_family_placement :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : Type*} (I : Finset ι) (J : ι → Finset κ)
      (T : ι → Set ℝ) (X : ι → ℝ → Vec) (Y : κ → ℝ → Torus)
      (a b Knew Kold : ι → κ → ℝ) (l ℓ dnew dold : ℝ),
      0 < l → 0 < ℓ → l * ℓ < 1 / 2 → 0 < dnew → 0 < dold →
      (∀ i ∈ I, StraightOn (X i) (T i)) →
      (∀ i ∈ I, ∀ t ∈ T i, l * (‖X i t‖ + ℓ) ≤ 1 / 4) →
      (∀ i ∈ I, ∀ j ∈ J i, a i j ≤ b i j) →
      (∀ i ∈ I, ∀ j ∈ J i, 0 ≤ Knew i j + Kold i j) →
      (∀ i ∈ I, ∀ j ∈ J i, ∀ s ∈ Icc (a i j) (b i j), ∀ t ∈ Icc (a i j) (b i j),
        dist (X i s) (X i t) ≤ Knew i j * |s - t|) →
      (∀ i ∈ I, ∀ j ∈ J i, TorusLipschitzOn l (Kold i j) (Icc (a i j) (b i j)) (Y j)) →
      (∀ i ∈ I, placementCost C (neighbors I T i).card ℓ dnew dold
        (J i) (a i) (b i) (Knew i) (Kold i) < 1) →
      ∃ y : ι → Vec, (∀ i ∈ I, y i ∈ closedBall (0 : Vec) ℓ) ∧
        FamilyApart I J T a b (l * dnew) (l * dold)
          (fun i t => scaledWrap l (X i t + y i)) Y := by
  obtain ⟨C, hC, chooseOne⟩ := exists_torus_placement
  refine ⟨C, hC, ?_⟩
  intro ι κ I J T X Y a b Knew Kold l ℓ dnew dold hl hℓ hsmall hnew hold
    hline hpos hab hK hX hY hcost
  let path (i : ι) (v : Vec) := fun t => scaledWrap l (X i t + v)
  let P (i : ι) (v : Vec) := v ∈ closedBall (0 : Vec) ℓ ∧
    SelfApart (l * dnew) (T i) (path i v) ∧
    ∀ j ∈ J i, OrbitApart (l * dold) (Icc (a i j) (b i j)) (path i v) (Y j)
  let R (i : ι) (v : Vec) (k : ι) (w : Vec) :=
    OrbitApart (l * dnew) (T i ∩ T k) (path i v) (path k w)
  have hsymm (i : ι) (v : Vec) (k : ι) (w : Vec) (h : R i v k w) : R k w i v := by
    unfold R at h ⊢
    rw [inter_comm]
    exact h.symm
  have hstep (i : ι) (hi : i ∈ I) (A : Finset ι) (hA : A ⊆ neighbors I T i)
      (f : ι → Vec) (hf : ∀ k ∈ A, P k (f k)) : ∃ v, P i v ∧ ∀ k ∈ A, R i v k (f k) := by
    have hkI (k : ι) (hk : k ∈ A) := (mem_neighbors.mp (hA hk)).1
    let Z := fun k t => X k t + f k
    have hZ (k : ι) (hk : k ∈ A) : StraightOn (Z k) (T i ∩ T k) :=
      (hline k (hkI k hk)).translate (f k) inter_subset_right
    have hZpos (k : ι) (hk : k ∈ A) (t : ℝ) (ht : t ∈ T i ∩ T k) :
        l * ‖Z k t‖ ≤ 1 / 4 := by
      have hfk := (hf k hk).1
      rw [mem_closedBall, dist_zero_right] at hfk
      exact (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add le_rfl hfk)) hl.le).trans
          (hpos k (hkI k hk) t ht.2)
    have hcostA : placementCost C A.card ℓ dnew dold (J i) (a i) (b i) (Knew i) (Kold i) < 1 :=
      lt_of_le_of_lt (placementCost_mono _ _ _ _ _ hℓ.le hnew.le
        (Nat.cast_le.mpr (Finset.card_le_card hA))) (hcost i hi)
    obtain ⟨v, hv, hself, hother, hprev⟩ :=
      chooseOne A (J i) (T i) T (X i) Z Y (a i) (b i) (Knew i) (Kold i) l ℓ dnew dold
        hl hℓ hsmall hnew hold (hline i hi) hZ (hpos i hi) hZpos
        (hab i hi) (hK i hi) (hX i hi) (hY i hi) hcostA
    exact ⟨v, ⟨hv, hself, hprev⟩, hother⟩
  obtain ⟨y, hy, hpair⟩ := select_neighbors I T P R hsymm hstep
  refine ⟨y, fun i hi => (hy i hi).1, fun i hi => (hy i hi).2.1, ?_,
    fun i hi => (hy i hi).2.2⟩
  intro i hi k hk hik t ht
  exact hpair i hi k hk hik ⟨t, ht⟩ t ht


/-- With old cell length τ₀ ≥ τ, the indices of old cells intersecting a given new window differ by less than 3. -/
private theorem overlap_count {A : Finset ι} (cell : ι → ℤ) {p base τ τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ : τ ≤ τ₀) (M : ℕ)
    (hm : ∀ j : ℤ, (A.filter (fun i => cell i = j)).card ≤ M)
    (hwin : ∀ i ∈ A, ∃ t : ℝ, |t - p| ≤ 2 * τ / 3 ∧
      |t - (base + τ₀ * cell i)| ≤ 2 * τ₀ / 3) :
    A.card ≤ M * 3 := by
  have hb (j : ℤ) (hj : j ∈ A.image cell) :
      |base + τ₀ * j - p| ≤ 4 * τ₀ / 3 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨t, ht, ht'⟩ := hwin i hi
    rw [abs_le] at ht ht' ⊢
    constructor <;> linarith
  refine (Finset.card_le_mul_card_image (f := cell) A M (fun j _ => hm j)).trans
    (Nat.mul_le_mul_left M ?_)
  by_cases h : (A.image cell).Nonempty
  · let m := (A.image cell).min' h
    have hmin := hb m (Finset.min'_mem _ h)
    have hc : A.image cell ⊆ Finset.Icc m (m + 2) := by
      intro j hj
      have hh : (j : ℝ) < (m : ℝ) + 3 := by
        apply (mul_lt_mul_iff_right₀ hτ₀).mp
        linarith [(abs_le.mp hmin).1, (abs_le.mp (hb j hj)).2]
      have hj' : j < m + 3 := by exact_mod_cast hh
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ j hj, by omega⟩
    exact (Finset.card_le_card hc).trans (by rw [Int.card_Icc]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- At most two orbits per new cell, leaving at most five other orbits intersecting a given window. -/
theorem neighbors_card_le_five {I : Finset ι} {T : ι → Set ℝ} (cell : ι → ℤ)
    {base τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ j : ℤ, (I.filter (fun i => cell i = j)).card ≤ 2)
    (hwin : ∀ i ∈ I, ∀ t ∈ T i, |t - (base + τ * cell i)| ≤ 2 * τ / 3)
    {i : ι} (hi : i ∈ I) : (neighbors I T i).card ≤ 5 := by
  let A := insert i (neighbors I T i)
  have hsub : A ⊆ I := Finset.insert_subset_iff.mpr ⟨hi, Finset.filter_subset _ _⟩
  have hcount : A.card ≤ 2 * 3 := by
    apply overlap_count (p := base + τ * cell i) (base := base) cell hτ le_rfl 2
    · intro j
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hm j)
    · intro k hk
      rcases Finset.mem_insert.mp hk with hki | hk'
      · subst k
        exact ⟨base + τ * cell i, by simp; positivity, by simp; positivity⟩
      · obtain ⟨hkI, _, t, ht, ht'⟩ := mem_neighbors.mp hk'
        exact ⟨t, hwin i hi t ht, hwin k hkI t ht'⟩
  have hnot : i ∉ neighbors I T i := fun h => (mem_neighbors.mp h).2.1 rfl
  unfold A at hcount
  rw [Finset.card_insert_of_notMem hnot] at hcount
  omega

/-- Combines the three intersecting time cells of each old layer, with at most two complete orbits per cell. -/
theorem prior_neighbors_card_le {J : Finset κ} {n : ℕ} (layer : κ → ℕ) (cell : κ → ℤ)
    (base τ₀ : ℕ → ℝ) {p τ : ℝ} (hτ : 0 < τ) (hscale : ∀ k < n, τ ≤ τ₀ k)
    (hlayer : ∀ j ∈ J, layer j < n)
    (hm : ∀ k < n, ∀ q : ℤ,
      ((J.filter (fun j => layer j = k)).filter (fun j => cell j = q)).card ≤ 2)
    (hwin : ∀ j ∈ J, ∃ t : ℝ, |t - p| ≤ 2 * τ / 3 ∧
      |t - (base (layer j) + τ₀ (layer j) * cell j)| ≤ 2 * τ₀ (layer j) / 3) :
    J.card ≤ 6 * n := by
  have hmap : ∀ j ∈ J, layer j ∈ Finset.range n :=
    fun j hj => Finset.mem_range.mpr (hlayer j hj)
  rw [← Finset.card_range n]
  refine Finset.card_le_mul_card_image_of_maps_to hmap 6 ?_
  intro k hk
  have hk' := Finset.mem_range.mp hk
  apply overlap_count (p := p) (base := base k) cell (hτ.trans_le (hscale k hk'))
    (hscale k hk') 2 (hm k hk')
  intro j hj
  obtain ⟨hj', hjk⟩ := Finset.mem_filter.mp hj
  simpa only [hjk] using hwin j hj'


private theorem overlap_length_le {a b p τ : ℝ} (hab : a ≤ b)
    (hwin : ∀ t ∈ Icc a b, |t - p| ≤ 2 * τ / 3) : b - a ≤ 4 * τ / 3 := by
  linarith [(abs_le.mp (hwin a (left_mem_Icc.mpr hab))).1,
    (abs_le.mp (hwin b (right_mem_Icc.mpr hab))).2]

/-- If the relative velocity times the new cell length is at most H, then each relative path segment has length at most 4H/3. -/
theorem placementCost_le_windows {C ℓ dnew dold H p τ : ℝ} {m n : ℕ}
    {J : Finset κ} {a b Knew Kold : κ → ℝ} (hℓ : 0 ≤ ℓ) (hnew : 0 ≤ dnew)
    (hold : 0 ≤ dold) (hH : 0 ≤ H) (hm : m ≤ 5) (hJ : J.card ≤ 6 * n)
    (hab : ∀ j ∈ J, a j ≤ b j)
    (hwin : ∀ j ∈ J, ∀ t ∈ Icc (a j) (b j), |t - p| ≤ 2 * τ / 3)
    (hK : ∀ j ∈ J, 0 ≤ Knew j + Kold j)
    (hspeed : ∀ j ∈ J, (Knew j + Kold j) * τ ≤ H) :
    placementCost C (m : ℝ) ℓ dnew dold J a b Knew Kold ≤
      uniformCost C 5 (6 * n) (4 * H / 3) ℓ dnew dold := by
  refine placementCost_le_uniform hℓ hnew (by positivity) (by exact_mod_cast hm)
    (by exact_mod_cast hJ) ?_
  intro j hj
  have hlen := overlap_length_le (hab j hj) (hwin j hj)
  exact (mul_le_mul_of_nonneg_left hlen (hK j hj)).trans (by linarith [hspeed j hj])

end CriticalNS.Rotations

end Shard_OrbitPlacement

section Shard_OrbitHill

/-!
# Rotational Equivariance of the Hill Vortex and Its Periodization

The unit vortex and smoothing step are equivariant under Euclidean orthogonal
transformations, while periodization requires preserving the integer lattice.
Lattice sums are reindexed on an arbitrary lift before projecting to the torus,
avoiding representative choices on the boundary of the half-open cube.
-/

namespace CriticalNS

open Rotations MeasureTheory
open scoped RealInnerProductSpace

namespace Hill

private theorem input_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x : Vec) :
    input (O ξ) (O x) = O (input ξ x) := by
  simp [input, k, cut]

private theorem V_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x : Vec) :
    V (O ξ) (O x) = O (V ξ x) := by
  simp [V, a, b, cut, R, z, O.inner_map_map]

private theorem pot_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x : Vec) :
    pot (O ξ) (O x) = pot ξ x := by
  simp [pot, k, a, cut, R, z, O.inner_map_map]

private theorem q_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x : Vec) :
    q (O ξ) (O x) = q ξ x := by
  simp [q, V_isometry, k, cut, s, z, O.inner_map_map]

private theorem dV_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x h : Vec) :
    dV (O ξ) (O x) (O h) = O (dV ξ x h) := by
  simp [dV, dk, db, b, R, z, O.inner_map_map]

private theorem dq_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (ξ x h : Vec) :
    dq (O ξ) (O x) (O h) = dq ξ x h := by
  simp [dq, V_isometry, dV_isometry, dk, s, z, k, cut, O.inner_map_map]

private theorem axis_sign (g : Gamma) (i j : Axis) :
    ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * axis (g.perm i) (g.perm j) = axis i j := by
  by_cases hij : i = j
  · subst j
    rcases Int.units_eq_one_or (g.ε i) with h | h <;> simp [h]
  · simp [hij]

private theorem flux_rotate (g : Gamma) (ξ x : Vec) (i j : Axis) :
    flux (rotate g ξ) i j (rotate g x) =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * flux ξ (g.perm i) (g.perm j) x := by
  simp only [flux, input_isometry, V_isometry, q_isometry, rotate_apply]
  rw [← axis_sign g i j]
  ring

private theorem dflux_rotate (g : Gamma) (ξ x h : Vec) (i j : Axis) :
    dflux (rotate g ξ) i j (rotate g x) (rotate g h) =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * dflux ξ (g.perm i) (g.perm j) x h := by
  simp only [dflux, dV_isometry, V_isometry, dq_isometry, rotate_apply,
    rotate_inner, dk, LinearIsometryEquiv.norm_map]
  rw [← axis_sign g i j]
  ring

/-! Both convolution variables rotate simultaneously; R may be the vector action, scalar identity, or tensor action. -/
private theorem average_covariant {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (O : Vec ≃ₗᵢ[ℝ] Vec) (R : F ≃L[ℝ] G) (K : Kernel)
    (hK : ∀ y, K.normed volume (O y) = K.normed volume y)
    {f : Vec → F} {f' : Vec → G} (hf : ∀ y, f' (O y) = R (f y)) (x : Vec) :
    average K f' (O x) = R (average K f x) := by
  rw [average_eq, average_eq,
    ← O.measurePreserving.integral_comp O.toMeasurableEquiv.measurableEmbedding
      (fun y => K.normed volume y • f' (O x - y)),
    ← R.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards with y
  rw [hK, ← map_sub, hf, map_smul]

end Hill

namespace Rotations

/-- Matrix rotation action matches the signs on both output coordinates. -/
private theorem conjugate_apply (g : Gamma) (M : Matrix Axis Axis ℝ) (i j : Axis) :
    (matrix g * M * (matrix g).transpose) i j =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * M (g.perm i) (g.perm j) := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, matrix_apply]
  ring

private theorem conjugate_outer (g : Gamma) (u v : Vec) :
    matrix g * Matrix.of (fun i j => u i * v j) * (matrix g).transpose =
      Matrix.of (fun i j => rotate g u i * rotate g v j) := by
  ext i j
  simp only [conjugate_apply, Matrix.of_apply, rotate_apply]
  ring

private theorem conjugate_flux (g : Gamma) (ξ x : Vec) :
    matrix g * Matrix.of (fun i j => Hill.flux ξ i j x) * (matrix g).transpose =
      Matrix.of (fun i j => Hill.flux (rotate g ξ) i j (rotate g x)) := by
  ext i j
  simp only [conjugate_apply, Matrix.of_apply, Hill.flux_rotate]

end Rotations

namespace Chart

private theorem lattice_act (g : Gamma) (k : Index) : lattice (act g k) = rotate g (lattice k) :=
  frequency_act g k

theorem wrap_rotate (g : Gamma) (x : Vec) : wrap (rotate g x) = act g (wrap x) :=
  project_act g x.ofLp

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Vec → F} {f' : Vec → G}

private theorem period_hasSum_iff (g : Gamma) (R : F ≃L[ℝ] G)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (x : Vec) (v : F) :
    HasSum (fun k : Index => f' (rotate g x + lattice k)) (R v) ↔
      HasSum (fun k : Index => f (x + lattice k)) v := by
  rw [← (actEquiv (A := ℤ) g).toEquiv.hasSum_iff]
  change HasSum (fun k : Index => f' (rotate g x + lattice (act g k))) (R v) ↔ _
  simp_rw [lattice_act, ← map_add, hf]
  exact R.hasSum'

private theorem period_summable_iff (g : Gamma) (R : F ≃L[ℝ] G)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (x : Vec) :
    Summable (fun k : Index => f' (rotate g x + lattice k)) ↔
      Summable (fun k : Index => f (x + lattice k)) := by
  rw [← (actEquiv (A := ℤ) g).toEquiv.summable_iff]
  change Summable (fun k : Index => f' (rotate g x + lattice (act g k))) ↔ _
  simp_rw [lattice_act, ← map_add, hf]
  exact R.summable

private theorem periodSum_rotate (g : Gamma) (R : F ≃L[ℝ] G)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (x : Vec) :
    periodSum f' (rotate g x) = R (periodSum f x) := by
  unfold periodSum
  rw [← (actEquiv (A := ℤ) g).toEquiv.tsum_eq (fun k => f' (rotate g x + lattice k)),
    R.map_tsum]
  refine tsum_congr fun k => ?_
  change f' (rotate g x + lattice (act g k)) = _
  rw [lattice_act, ← map_add, hf]

theorem period_rotate (g : Gamma) (R : F ≃L[ℝ] G)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (p : Torus) :
    period f' (act g p) = R (period f p) := by
  obtain ⟨x, rfl⟩ : ∃ x, wrap x = p := ⟨rep p, wrap_rep p⟩
  rw [← wrap_rotate, period_wrap, period_wrap, periodSum_rotate g R hf]

private theorem scaled_rotate (g : Gamma) (R : F ≃L[ℝ] G)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (a : ℝ) (x : Vec) :
    scaled a f' (rotate g x) = R (scaled a f x) := by
  rw [scaled, scaled, ← map_smul, hf]

private theorem averaged_rotate (g : Gamma) (R : F ≃L[ℝ] G) (a : ℝ) (K : Hill.Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y)
    (hf : ∀ y, f' (rotate g y) = R (f y)) (p : Torus) :
    averaged a K f' (act g p) = R (averaged a K f p) :=
  period_rotate g R (scaled_rotate g R
    (Hill.average_covariant (rotate g) R K hK hf) a) p

end Chart


namespace Hill

private theorem average_input_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (K : Kernel)
    (hK : ∀ y, K.normed volume (O y) = K.normed volume y) (ξ x : Vec) :
    average K (input (O ξ)) (O x) = O (average K (input ξ) x) :=
  average_covariant O O.toContinuousLinearEquiv K hK (input_isometry O ξ) x

private theorem average_V_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (K : Kernel)
    (hK : ∀ y, K.normed volume (O y) = K.normed volume y) (ξ x : Vec) :
    average K (V (O ξ)) (O x) = O (average K (V ξ) x) :=
  average_covariant O O.toContinuousLinearEquiv K hK (V_isometry O ξ) x

private theorem average_q_isometry (O : Vec ≃ₗᵢ[ℝ] Vec) (K : Kernel)
    (hK : ∀ y, K.normed volume (O y) = K.normed volume y) (ξ x : Vec) :
    average K (q (O ξ)) (O x) = average K (q ξ) x :=
  average_covariant O (ContinuousLinearEquiv.refl ℝ ℝ) K hK (q_isometry O ξ) x

end Hill

namespace Chart

private theorem averaged_rotate_factor (g : Gamma) (a : ℝ) (K : Hill.Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y)
    {f f' : Vec → ℝ} {c : ℝ} (hf : ∀ y, f' (rotate g y) = c * f y) (p : Torus) :
    averaged a K f' (act g p) = c * averaged a K f p := by
  have h : ∀ y, f' (rotate g y) =
      ContinuousLinearEquiv.refl ℝ ℝ (f y * c) := by
    intro y
    rw [hf, mul_comm]
    rfl
  have he := averaged_rotate (f := fun y => f y * c) g (ContinuousLinearEquiv.refl ℝ ℝ)
    a K hK h p
  rw [averaged_mul_const] at he
  exact he.trans (mul_comm _ _)

private theorem averaged_flux_rotate (g : Gamma) (a : ℝ) (K : Hill.Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y)
    (ξ : Vec) (i j : Axis) (p : Torus) :
    averaged a K (Hill.flux (rotate g ξ) i j) (act g p) =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) *
        averaged a K (Hill.flux ξ (g.perm i) (g.perm j)) p :=
  averaged_rotate_factor g a K hK (fun y => Hill.flux_rotate g ξ y i j) p

end Chart

namespace Rotations

open Fourier

theorem push_eq_of_rotate {u v : Slice} (g : Gamma)
    (h : ∀ x, v (act g x) = rotate g (u x)) : push g u = v := by
  funext x
  rw [push, ← h, act_act_inv]

private theorem push_translated (g : Gamma) (u : Slice) (p : Torus) (A : ℝ) :
    push g (fun x => A • u (x - p)) = fun x => A • push g u (x - act g p) := by
  funext x
  simp only [push, act_sub, act_inv_act, map_smul]

/-- Sums over all 24 copies after rotating both direction and center. -/
@[expose] def pulseOrbit (u : Vec → Slice) (ξ : Vec) (p : Torus) (A : ℝ) : Slice :=
  fun x => ∑ g, A • u (rotate g ξ) (x - act g p)

private theorem pulseOrbit_eq {u : Vec → Slice} {ξ : Vec} (hu : ∀ g, push g (u ξ) = u (rotate g ξ))
    (p : Torus) (A : ℝ) : pulseOrbit u ξ p A = orbit (fun x => A • u ξ (x - p)) := by
  funext x
  simp only [pulseOrbit, orbit, push_translated, hu]

theorem pulseOrbit_equivariant {u : Vec → Slice} {ξ : Vec}
    (hu : ∀ g, push g (u ξ) = u (rotate g ξ)) (p : Torus) (A : ℝ) :
    Equivariant (pulseOrbit u ξ p A) := by
  rw [pulseOrbit_eq hu]
  exact orbit_equivariant _

private theorem pulseOrbit_leray {u : Vec → Slice} {ξ : Vec}
    (hu : ∀ g, push g (u ξ) = u (rotate g ξ)) (hs : SmoothSlice (u ξ))
    (p : Torus) (A : ℝ) :
    leray (pulseOrbit u ξ p A) = pulseOrbit (fun η => leray (u η)) ξ p A := by
  have ht : SmoothSlice (fun x => u ξ (x + -p)) := fun i => smooth_translate (hs i) (-p)
  have hp (g : Gamma) : push g (leray (u ξ)) = leray (u (rotate g ξ)) := by
    rw [← leray_push hs, hu]
  rw [pulseOrbit_eq hu, pulseOrbit_eq (u := fun η => leray (u η)) hp]
  simp only [sub_eq_add_neg]
  change leray (orbit (A • fun x => u ξ (x + -p))) =
    orbit (A • fun x => leray (u ξ) (x + -p))
  rw [leray_orbit (ht.smul A), leray_smul ht, leray_translate hs]

private theorem pulseOrbit_smooth {u : Vec → Slice} {ξ : Vec}
    (hu : ∀ g, push g (u ξ) = u (rotate g ξ)) (hs : SmoothSlice (u ξ))
    (p : Torus) (A : ℝ) : SmoothSlice (pulseOrbit u ξ p A) := by
  rw [pulseOrbit_eq hu]
  simp only [sub_eq_add_neg]
  have ht : SmoothSlice (fun x => u ξ (x + -p)) := fun i => smooth_translate (hs i) (-p)
  exact smooth_orbit (ht.smul A)

theorem pulseOrbit_zero {u : Vec → Slice} {ξ : Vec}
    (hu : ∀ g, push g (u ξ) = u (rotate g ξ)) {r : ℝ}
    (hs : ∀ x, r ≤ flatDist x 0 → u ξ x = 0) (p : Torus) (A : ℝ) {x : Torus}
    (hx : flatDist p 0 + r ≤ flatDist x 0) : pulseOrbit u ξ p A x = 0 := by
  rw [pulseOrbit_eq hu, orbit]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [push, hs, smul_zero, map_zero]
  have h := flatDist_triangle (act g⁻¹ x) p 0
  have he : flatDist (act g⁻¹ x) 0 = flatDist x 0 := by
    simpa only [act_zero] using flatDist_act g⁻¹ x 0
  have hdist : flatDist (act g⁻¹ x - p) 0 = flatDist (act g⁻¹ x) p := by
    simpa only [sub_self] using flatDist_sub (act g⁻¹ x) p p
  linarith

private theorem pulseOrbit_curlOff {u : Vec → Slice} {ξ : Vec}
    (hu : ∀ g, push g (u ξ) = u (rotate g ξ)) (hs : SmoothSlice (u ξ)) {r : ℝ}
    (hz : ∀ x, r ≤ flatDist x 0 → u ξ x = 0) (p : Torus) (A : ℝ) :
    CurlOff {x | flatDist x 0 ≤ flatDist p 0 + r}
      (pulseOrbit (fun η => leray (u η)) ξ p A) := by
  rw [← pulseOrbit_leray hu hs, curlOff_leray_iff (pulseOrbit_smooth hu hs p A)]
  exact curlOff_of_compact fun _ hx => pulseOrbit_zero hu hz p A (le_of_not_ge hx)

end Rotations

namespace Hill

open Chart Fourier

variable {a : ℝ} {K : Kernel}

private theorem periodInput_rotate (g : Gamma) (a : ℝ) (K : Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y) (ξ : Vec) (p : Torus) :
    periodInput a K (rotate g ξ) (act g p) = rotate g (periodInput a K ξ p) :=
  averaged_rotate g (rotate g).toContinuousLinearEquiv a K hK (input_isometry (rotate g) ξ) p

theorem periodInput_push (g : Gamma) (a : ℝ) (K : Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y) (ξ : Vec) :
    push g (periodInput a K ξ) = periodInput a K (rotate g ξ) :=
  push_eq_of_rotate g (periodInput_rotate g a K hK ξ)

theorem periodVelocity_push (g : Gamma) (ha : 0 < a) (hs : a * K.rOut < 1 / 2)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y) (ξ : Vec) :
    push g (periodVelocity a K ξ) = periodVelocity a K (rotate g ξ) := by
  rw [periodVelocity, ← leray_push (smooth_periodInput ha hs ξ), periodInput_push g a K hK]
  rfl

private theorem periodVelocity_rotate (g : Gamma) (ha : 0 < a) (hs : a * K.rOut < 1 / 2)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y) (ξ : Vec) (p : Torus) :
    periodVelocity a K (rotate g ξ) (act g p) = rotate g (periodVelocity a K ξ p) := by
  rw [← periodVelocity_push g ha hs hK, push, act_inv_act]

private theorem periodPressure_rotate (g : Gamma) (a : ℝ) (K : Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y) (ξ : Vec) (p : Torus) :
    periodPressure a K (rotate g ξ) (act g p) = periodPressure a K ξ p :=
  averaged_rotate g (ContinuousLinearEquiv.refl ℝ ℝ) a K hK (q_isometry (rotate g) ξ) p

private theorem periodTensor_rotate (g : Gamma) (a : ℝ) (K : Kernel)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y)
    (ξ : Vec) (i j : Axis) (p : Torus) :
    periodTensor a K (rotate g ξ) i j (act g p) =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * periodTensor a K ξ (g.perm i) (g.perm j) p := by
  apply averaged_rotate_factor g a K hK
  intro y
  rw [V_isometry, rotate_apply, rotate_apply]
  ring

private theorem periodError_rotate (g : Gamma) (ha : 0 < a) (hs : a * K.rOut < 1 / 2)
    (hK : ∀ y, K.normed volume (rotate g y) = K.normed volume y)
    (ξ : Vec) (i j : Axis) (p : Torus) :
    periodError a K (rotate g ξ) i j (act g p) =
      ((g.ε i : ℤ) : ℝ) * (g.ε j : ℤ) * periodError a K ξ (g.perm i) (g.perm j) p := by
  simp only [periodError, Pi.sub_apply, squareTensor, periodVelocity_rotate g ha hs hK,
    periodTensor_rotate g a K hK, rotate_apply]
  ring

variable {ε : ℝ}

/-- The explicit radial kernel provides the common smoothing required for all rotated copies. -/
private theorem bump_periodInput_push (hε : 0 < ε) (a : ℝ) (ξ : Vec) (g : Gamma) :
    push g (periodInput a (bump hε) ξ) = periodInput a (bump hε) (rotate g ξ) :=
  periodInput_push g a (bump hε) (bump_normed_isometry hε (rotate g)) ξ

private theorem bump_periodVelocity_push (hε : 0 < ε) (ha : 0 < a) (hs : a * ε < 1 / 2)
    (ξ : Vec) (g : Gamma) :
    push g (periodVelocity a (bump hε) ξ) = periodVelocity a (bump hε) (rotate g ξ) :=
  periodVelocity_push (K := bump hε) g ha hs (bump_normed_isometry hε (rotate g)) ξ

private theorem input_orbit_equivariant (hε : 0 < ε) (a : ℝ) (ξ : Vec) (p : Torus) (A : ℝ) :
    Equivariant (pulseOrbit (periodInput a (bump hε)) ξ p A) :=
  pulseOrbit_equivariant (bump_periodInput_push hε a ξ) p A

private theorem velocity_orbit_equivariant (hε : 0 < ε) (ha : 0 < a) (hs : a * ε < 1 / 2)
    (ξ : Vec) (p : Torus) (A : ℝ) :
    Equivariant (pulseOrbit (periodVelocity a (bump hε)) ξ p A) :=
  pulseOrbit_equivariant (bump_periodVelocity_push hε ha hs ξ) p A

private theorem leray_input_orbit (hε : 0 < ε) (ha : 0 < a) (hs : a * ε < 1 / 2)
    (ξ : Vec) (p : Torus) (A : ℝ) :
    leray (pulseOrbit (periodInput a (bump hε)) ξ p A) =
      pulseOrbit (periodVelocity a (bump hε)) ξ p A :=
  pulseOrbit_leray (bump_periodInput_push hε a ξ)
    (smooth_periodInput (K := bump hε) ha hs ξ) p A

private theorem input_orbit_zero (hε : 0 < ε) (ha : 0 < a) (ξ : Vec) (p : Torus) (A : ℝ)
    {x : Torus} (hx : flatDist p 0 + a * (1 + ε) ≤ flatDist x 0) :
    pulseOrbit (periodInput a (bump hε)) ξ p A x = 0 :=
  pulseOrbit_zero (bump_periodInput_push hε a ξ) (r := a * (1 + ε))
    (fun _ hy => periodInput_zero ha (bump hε) ξ hy) p A hx

private theorem velocity_orbit_curlOff (hε : 0 < ε) (ha : 0 < a) (hs : a * ε < 1 / 2)
    (ξ : Vec) (p : Torus) (A : ℝ) :
    CurlOff {x | flatDist x 0 ≤ flatDist p 0 + a * (1 + ε)}
      (pulseOrbit (periodVelocity a (bump hε)) ξ p A) :=
  pulseOrbit_curlOff (bump_periodInput_push hε a ξ)
    (smooth_periodInput (K := bump hε) ha hs ξ) (r := a * (1 + ε))
    (fun _ hy => periodInput_zero ha (bump hε) ξ hy) p A

end Hill

end CriticalNS

end Shard_OrbitHill

section Shard_PeriodicTravel

/-! Traveling-wave identity under periodic projection and the actual error tensor, periodizing only integrable quantities throughout. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Fourier Chart

variable {a : ℝ} {K : Kernel} {ξ : Vec}

private theorem averaged_flux (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (i j : Axis) :
    averaged a K (flux ξ i j) =
      (periodTensor a K ξ - directionalTensor (periodInput a K ξ) ξ -
        isotropic (periodPressure a K ξ)) i j := by
  have hm := tensor_integrable hξ i j
  have hi : Integrable (fun y => input ξ y i) :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp (input_integrable ξ)
  have hw := hi.mul_const (ξ j)
  have hmw : Integrable (fun y => V ξ y i * V ξ y j - input ξ y i * ξ j) := hm.sub hw
  have hp := (q_integrable hξ).mul_const (axis i j)
  unfold flux
  rw [averaged_sub ha hK hmw hp, averaged_sub ha hK hm hw,
    averaged_mul_const, averaged_mul_const, ← averaged_coord ha hK (input_integrable ξ)]
  funext x
  change periodTensor a K ξ i j x - periodInput a K ξ x i * ξ j - periodPressure a K ξ x * axis i j =
    periodTensor a K ξ i j x - ξ j * periodInput a K ξ x i - axis i j * periodPressure a K ξ x
  ring

private theorem period_flux_div (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    tensorDiv (periodTensor a K ξ - directionalTensor (periodInput a K ξ) ξ -
      isotropic (periodPressure a K ξ)) = 0 := by
  ext x i
  rw [tensorDiv_apply]
  simp_rw [← averaged_flux ha hK hξ]
  exact averaged_div ha hK (flux_integrable hξ i) (average_flux_div hξ K i) x

private theorem periodic_travel (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    leray (tensorDiv (periodTensor a K ξ)) = along ξ (periodVelocity a K ξ) :=
  project_travel (smooth_periodTensor ha hK hξ) (smooth_periodInput ha hK ξ)
    (smooth_periodPressure ha hK hξ) ξ (period_flux_div ha hK hξ)

theorem smooth_squareTensor {u : Slice} (hu : SmoothSlice u) : SmoothTensor (squareTensor u) :=
  fun i j => (hu i).mul (hu j)

theorem smooth_periodError (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    SmoothTensor (periodError a K ξ) :=
  (smooth_squareTensor (smooth_periodVelocity ha hK ξ)).sub (smooth_periodTensor ha hK hξ)

theorem periodic_travel_error (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    leray (tensorDiv (squareTensor (periodVelocity a K ξ))) - along ξ (periodVelocity a K ξ) =
      leray (tensorDiv (periodError a K ξ)) := by
  have hs := smooth_squareTensor (smooth_periodVelocity ha hK ξ)
  have hm : SmoothTensor (periodTensor a K ξ) := smooth_periodTensor ha hK hξ
  change _ = leray (tensorDiv (squareTensor (periodVelocity a K ξ) - periodTensor a K ξ))
  rw [tensorDiv_sub hs hm, leray_sub hs.div hm.div, periodic_travel ha hK hξ]


end CriticalNS.Hill

end Shard_PeriodicTravel

section Shard_TensorCopies

/-! Error from other copies in the periodic tensor: with physical radius a = Lr, both the zeroth-order a⁶ term and weighted first-order a⁷ term are retained. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Chart
open scoped Real

variable {ξ : Vec} {K : Kernel} {a : ℝ}

@[expose] def tensorUnit (ξ : Vec) (i j : Axis) (x : Vec) := component ξ i x * component ξ j x
@[expose] def tensorPartial (ξ : Vec) (i j l : Axis) (x : Vec) :=
  component ξ i x * partialV ξ l j x + component ξ j x * partialV ξ l i x

private theorem tensor_partial_integrable (hξ : ‖ξ‖ = 1) (i j l : Axis) :
    Integrable (tensorPartial ξ i j l) :=
  ((partial_integrable hξ l j).mul_of_top_right (component_top hξ i)).add
    ((partial_integrable hξ l i).mul_of_top_right (component_top hξ j))

private theorem tensor_decay (hξ : ‖ξ‖ = 1) (i j : Axis) (x : Vec) :
    ‖tensorUnit ξ i j x‖ ≤ 36 / R x^6 := by
  rw [Real.norm_eq_abs, tensorUnit, abs_mul]
  have h (q : Axis) := (coord_le (V ξ x) q).trans (V_decay hξ x)
  refine (mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))).trans_eq ?_
  rw [div_mul_div_comm]
  ring

private theorem tensor_partial_decay (hξ : ‖ξ‖ = 1) (i j l : Axis) (x : Vec) :
    ‖tensorPartial ξ i j l x‖ ≤ 264 / R x^7 := by
  have h (p q : Axis) : |component ξ p x * partialV ξ l q x| ≤ 132 / R x^7 := by
    have hv := (coord_le (V ξ x) p).trans (V_decay hξ x)
    have hd := (coord_le (dV ξ x (axis l)) q).trans (dV_decay hξ x (axis_norm l))
    rw [abs_mul]
    refine (mul_le_mul hv hd (abs_nonneg _) ((abs_nonneg _).trans hv)).trans_eq ?_
    rw [div_mul_div_comm]
    ring
  rw [Real.norm_eq_abs, tensorPartial]
  exact (abs_add_le _ _).trans ((add_le_add (h i j) (h j i)).trans_eq (by ring))

private theorem weighted_partial_averaged {f g : Vec → ℝ} (ha : 0 < a) (hk : a*K.rOut < 1/2)
    (hf : Integrable f) (l : Axis)
    (hd : ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x, f x * fderiv ℝ ψ x (axis l)) = -(∫ x, g x * ψ x)) (x : Vec) :
    a * partialX l (averaged a K f) (wrap x) = periodSum (scaled a (average K g)) x := by
  rw [partialX_averaged ha hk hf, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [scaled_deriv ((average_smooth K hf.locallyIntegrable).differentiable (by simp)),
    smul_eq_mul, mul_inv_cancel_left₀ ha.ne', average_weak_partial K hf.locallyIntegrable hd]
  rfl


/-! Difference between the central copy and the periodization for a single tensor component, using weighted first-order partial derivatives before rescaling volume. -/
theorem tensor_copies (ha : 0 < a) (hk : a*K.rOut < 1/2)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (i j l : Axis) :
    (∫ x in cube, ‖periodTensor a K ξ i j (wrap x) -
      scaled a (average K (tensorUnit ξ i j)) x‖) ≤ 24576 * π * a^6 ∧
    (∫ x in cube, ‖a * partialX l (periodTensor a K ξ i j) (wrap x) -
      scaled a (average K (tensorPartial ξ i j l)) x‖) ≤ 540672 * π * a^7 := by
  have hf : Integrable (tensorUnit ξ i j) := tensor_integrable hξ i j
  have hg := tensor_partial_integrable hξ i j l
  have h0 := average_decay (by norm_num : (0:ℝ) ≤ 36)
    hf.locallyIntegrable (tensor_decay hξ i j) hK
  have h1 := average_decay (by norm_num : (0:ℝ) ≤ 264)
    hg.locallyIntegrable (tensor_partial_decay hξ i j l) hK
  change (∫ x in cube, ‖averaged a K (tensorUnit ξ i j) (wrap x) - _‖) ≤ _ ∧
    (∫ x in cube, ‖a * partialX l (averaged a K (tensorUnit ξ i j)) (wrap x) - _‖) ≤ _
  simp_rw [averaged_wrap, weighted_partial_averaged (g := tensorPartial ξ i j l) ha hk
    hf l (tensor_weak_partial hξ i j l)]
  constructor
  · refine (other_scaled_decay ha (average_isIntegrable K hf) 2 (by positivity) h0).trans_eq ?_
    norm_num
    ring
  · refine (other_scaled_decay ha (average_isIntegrable K hg) 3 (by positivity) h1).trans_eq ?_
    norm_num
    ring


end CriticalNS.Hill

end Shard_TensorCopies

section Shard_BogovskiiSecond

/-! The two inversions for the symmetric tensor use the lossless and
logarithmic bounds, respectively; when the first directional derivative falls on
the density, the derivative mass still loses only one power of R⁻¹. -/
namespace CriticalNS.Bogovskii

open Set Metric MeasureTheory
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {K : Vec → F} {A B R s : ℝ} {w : ℝ → ℝ} {v u : Vec}

theorem dirs_add {g h : Vec → F} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (l : List Vec) :
    dirs l (g+h) = dirs l g + dirs l h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [dirs_cons,ih,dirs_cons,dirs_cons]
    funext x
    unfold dir
    rw [fderiv_add ((contDiff_dirs hg l).differentiable (by simp) x)
      ((contDiff_dirs hh l).differentiable (by simp) x)]
    rfl

theorem integrable_dirs_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (l : List Vec) :
    Integrable (dirs l (weighted w ρ f K)) := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  refine (contDiff_dirs (contDiff_weighted hρ hf hsρ hsf hK hw) l).continuous.integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_segJoin hρc hfc)
    (((subset_tsupport _).trans (tsupport_dirs _ l)).trans (tsupport_weighted w hρc hfc K))

theorem dirs_dir_weighted [CompleteSpace F] (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (v : Vec) (l : List Vec) :
    dirs l (dir v (weighted w ρ f K)) =
      dirs l (weighted w ρ (dir v f) K) + dirs l (weighted w (dir v ρ) f K) := by
  have he : dir v (weighted w ρ f K) =
      weighted w ρ (dir v f) K + weighted w (dir v ρ) f K :=
    funext (dir_weighted hρ hf hsρ hsf hK hw v)
  rw [he]
  exact dirs_add (contDiff_weighted hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v f).trans hsf) hK hw)
    (contDiff_weighted (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ) hsf hK hw) l

private theorem mass_dirs_dir_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hw : ContDiff ℝ ∞ w) (v : Vec) (l : List Vec) :
    mass (dirs l (dir v (weighted w ρ f id))) ≤
      mass (dirs l (weighted w ρ (dir v f) id)) + mass (dirs l (weighted w (dir v ρ) f id)) := by
  rw [dirs_dir_weighted hρ hf hsρ hsf contDiff_id hw]
  exact mass_add_le (integrable_dirs_weighted hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v f).trans hsf) contDiff_id hw l)
    (integrable_dirs_weighted (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ)
      hsf contDiff_id hw l)

theorem mass_second_raw (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    mass (dir u (dir v (weighted w (density hR) f id))) ≤
      inverseCost * (R * mass (dir u (dir v f)) + mass (dir v f) +
        mass (dir u f) + R⁻¹ * mass f) := by
  have h := mass_dirs_dir_weighted (density_smooth hR) hf (density_tsupport hR).subset
    hsf hw v [u]
  have h₁ := mass_first_raw hR (contDiff_dir v hf) ((tsupport_dir v f).trans hsf) hw hw₁ hu
  have h₂ := mass_profile_raw hR (contDiff_dir v (density_smooth hR)) hf
    ((tsupport_dir v _).trans (density_tsupport hR).subset) hsf hw hw₁
    (mass_density_dir_le hR hv) (mass_density_dir_dir_le hR hv hu)
  refine (h.trans (add_le_add h₁ h₂)).trans_eq ?_
  unfold inverseCost
  field_simp
  ring

theorem mass_second_log (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (dir u (dir v (weighted w (density hR) f id))) ≤
      inverseCost * ((1+Real.log (R/s)) * (mass (dir v f) + R⁻¹ * mass f)
        + s * (mass (dir u (dir v f)) + R⁻¹ * mass (dir u f))) := by
  have h := mass_dirs_dir_weighted (density_smooth hR) hf (density_tsupport hR).subset
    hsf hw v [u]
  have h₁ := mass_first_log hR (contDiff_dir v hf) ((tsupport_dir v f).trans hsf) hw hw₁ hu hs hsR
  have h₂ := mass_profile_log hR (contDiff_dir v (density_smooth hR)) hf
    ((tsupport_dir v _).trans (density_tsupport hR).subset) hsf hw hw₁
    (mass_density_dir_le hR hv) (mass_density_dir_dir_le hR hv hu) hu hs hsR
  refine (h.trans (add_le_add h₁ h₂)).trans_eq ?_
  unfold inverseCost
  ring

end CriticalNS.Bogovskii

end Shard_BogovskiiSecond
