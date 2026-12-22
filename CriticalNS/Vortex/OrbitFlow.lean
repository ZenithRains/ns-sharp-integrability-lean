module

public import CriticalNS.Vortex.OrbitPlacement
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 闭窗口上的理想路径和带漂移中心

路径在欧氏空间中提升，漂移在尺度 l 对应的环面点处取值。时间导数用闭区间
内的导数，故方程也约束振幅为零的时段。漂移误差单独估计以消去主速度。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Rotations

open Set Metric
open scoped NNReal Topology

def IdealMotion (I : Set ℝ) (A : ℝ → ℝ) (ξ : Vec) (X : ℝ → Vec) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt X (A t • ξ) I t

def CenterMotion (l : ℝ) (I : Set ℝ) (V : Velocity) (A : ℝ → ℝ) (ξ : Vec) (X : ℝ → Vec) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt X (A t • ξ + V t (scaledWrap l (X t))) I t

def idealPath (a : ℝ) (x ξ : Vec) (A : ℝ → ℝ) (t : ℝ) : Vec :=
  x + (∫ r in a..t, A r) • ξ

variable {a b l M U : ℝ} {I : Set ℝ} {x ξ y : Vec}
  {X Y X₀ : ℝ → Vec} {V : Velocity} {A : ℝ → ℝ}

@[simp] theorem idealPath_initial (a : ℝ) (x ξ : Vec) (A : ℝ → ℝ) :
    idealPath a x ξ A a = x := by simp [idealPath]

theorem idealPath_straight (a : ℝ) (x ξ : Vec) (A : ℝ → ℝ) (I : Set ℝ) :
    StraightOn (idealPath a x ξ A) I :=
  ⟨x, ξ, fun t _ => ⟨∫ r in a..t, A r, rfl⟩⟩

theorem idealPath_motion (hA : ContinuousOn A (Icc a b)) (x ξ : Vec) :
    IdealMotion (Icc a b) A ξ (idealPath a x ξ A) := by
  intro t ht
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have h : HasDerivWithinAt (fun t => ∫ r in a..t, A r) (A t) (Icc a b) t := by
    have hc : ContinuousOn (Function.uncurry (fun r (_ : ℝ) => A r))
        (Icc a b ×ˢ (univ : Set ℝ)) :=
      hA.comp continuous_fst.continuousOn fun _ hr => hr.1
    have hh := ODE.hasDerivWithinAt_picard_Icc (α := fun _ => (0 : ℝ)) ha hc
      continuousOn_const (fun _ _ => mem_univ _) 0 ht
    exact hh.congr_of_mem (fun r _ => by rw [ODE.picard_apply, zero_add]) ht
  exact (h.smul_const ξ).const_add x

theorem IdealMotion.rotated (h : IdealMotion I A ξ X) (g : Gamma) :
    IdealMotion I A (rotate g ξ) (fun t => rotate g (X t)) := by
  intro t ht
  rw [← map_smul]
  exact (rotate g).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (h t ht)

theorem CenterMotion.rotated (h : CenterMotion l I V A ξ X)
    (hV : ∀ t ∈ I, Equivariant (V t)) (g : Gamma) :
    CenterMotion l I V A (rotate g ξ) (fun t => rotate g (X t)) := by
  intro t ht
  rw [scaledWrap_rotate, hV t ht, ← map_smul, ← map_add]
  exact (rotate g).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (h t ht)

theorem CenterMotion.continuousOn (h : CenterMotion l I V A ξ X) : ContinuousOn X I :=
  fun t ht => (h t ht).continuousWithinAt

theorem CenterMotion.interior (h : CenterMotion l (Icc a b) V A ξ X)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt X (A t • ξ + V t (scaledWrap l (X t))) t :=
  (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem CenterMotion.speed (h : CenterMotion l I V A ξ X)
    {t : ℝ} (ht : t ∈ I) (hξ : ‖ξ‖ = 1) (ha : 0 ≤ A t)
    (hv : ‖V t (scaledWrap l (X t))‖ ≤ M) :
    ∃ v, HasDerivWithinAt X v I t ∧ ‖v‖ ≤ A t + M := by
  refine ⟨_, h t ht, (norm_add_le _ _).trans (add_le_add ?_ hv)⟩
  rw [norm_smul, hξ, mul_one, Real.norm_of_nonneg ha]

theorem IdealMotion.speed_bound (h : IdealMotion (Icc a b) A ξ X)
    (hA : ∀ t ∈ Icc a b, |A t| * ‖ξ‖ ≤ U) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (X s) (X t) ≤ U * |s - t| := by
  intro s hs t ht
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun r => A r • ξ) h (by simpa only [norm_smul, Real.norm_eq_abs] using hA) ht hs

theorem CenterMotion.speed_bound (h : CenterMotion l (Icc a b) V A ξ X)
    (hA : ∀ t ∈ Icc a b, |A t| * ‖ξ‖ ≤ U)
    (hV : ∀ t ∈ Icc a b, ‖V t (scaledWrap l (X t))‖ ≤ M) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (X s) (X t) ≤ (U + M) * |s - t| := by
  intro s hs t ht
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  refine (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun r => A r • ξ + V r (scaledWrap l (X r))) h ?_ ht hs
  intro r hr
  refine (norm_add_le _ _).trans (add_le_add ?_ (hV r hr))
  rw [norm_smul, Real.norm_eq_abs]
  exact hA r hr

theorem CenterMotion.lipschitzOnWith (h : CenterMotion l (Icc a b) V A ξ X)
    (hA : ∀ t ∈ Icc a b, |A t| * ‖ξ‖ ≤ U)
    (hV : ∀ t ∈ Icc a b, ‖V t (scaledWrap l (X t))‖ ≤ M) :
    LipschitzOnWith (U + M).toNNReal X (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [Real.dist_eq]
  exact (h.speed_bound hA hV s hs t ht).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

theorem CenterMotion.difference (h : CenterMotion l I V A ξ X)
    (h₀ : IdealMotion I A ξ X₀) :
    ∀ t ∈ I, HasDerivWithinAt (fun t => X t - X₀ t) (V t (scaledWrap l (X t))) I t := by
  intro t ht
  simpa only [add_sub_cancel_left] using (h t ht).fun_sub (h₀ t ht)

theorem CenterMotion.drift (h : CenterMotion l (Icc a b) V A ξ X)
    (h₀ : IdealMotion (Icc a b) A ξ X₀) (hinit : X a = X₀ a + y)
    (hV : ∀ t ∈ Icc a b, ‖V t (scaledWrap l (X t))‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (X₀ t + y) (X t) ≤ M * (t - a) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hdiff := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (h.difference h₀) hV ha ht
  rw [hinit, add_sub_cancel_left, ← sub_add_eq_sub_sub, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.1)] at hdiff
  rwa [dist_comm, dist_eq_norm]

/-- 速度有界时，取半径为速度界乘以整个窗口长度。空间 Lipschitz 常数
只需有限，无需它与窗口长度的乘积小于一。 -/
theorem exists_window_solution {f : ℝ → Vec → Vec} {K : ℝ≥0} (hab : a ≤ b)
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hM : ∀ t ∈ Icc a b, ∀ x, ‖f t x‖ ≤ M) (x : Vec) :
    ∃ X : ℝ → Vec, X a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt X (f t (X t)) (Icc a b) t := by
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  let r := M.toNNReal * (b - a).toNNReal
  have hp : IsPicardLindelof f t₀ x r 0 M.toNNReal K := by
    refine ⟨fun t ht => (hK t ht).lipschitzOnWith, fun z _ => hc z,
      fun t ht z _ => (hM t ht z).trans (Real.le_coe_toNNReal _), ?_⟩
    simp only [t₀, r, NNReal.coe_zero, sub_zero, sub_self, max_eq_left (sub_nonneg.mpr hab),
      NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hab), le_refl]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem window_solution_unique {f : ℝ → Vec → Vec} {K : ℝ≥0}
    (hK : ∀ t ∈ Ico a b, LipschitzWith K (f t))
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (f t (X t)) (Icc a b) t)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (f t (Y t)) (Icc a b) t)
    (hinit : X a = Y a) : EqOn X Y (Icc a b) := by
  refine ODE_solution_unique_of_mem_Icc_right (v := f) (s := fun _ => univ)
    (fun t ht => (hK t ht).lipschitzOnWith)
    (HasDerivWithinAt.continuousOn hX) ?_ (fun _ _ => mem_univ _)
    (HasDerivWithinAt.continuousOn hY) ?_ (fun _ _ => mem_univ _) hinit
  · exact fun t ht => (hX t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · exact fun t ht => (hY t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)

/-- 从单位环面上的空间 Lipschitz 界得到重标度提升的界。 -/
theorem scaled_lipschitz {K : ℝ≥0} (hl : 0 < l) {v : Slice}
    (hK : ∀ p q, dist (v p) (v q) ≤ K * flatDist p q) :
    LipschitzWith (K * l.toNNReal) (fun x => v (scaledWrap l x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hl.le, mul_assoc]
  exact (hK _ _).trans (mul_le_mul_of_nonneg_left (flatDist_scaledWrap_le hl x y) K.2)

theorem translated_lipschitz {K : ℝ≥0} {f : Vec → Vec}
    (hK : LipschitzWith K f) (u : Vec) :
    LipschitzWith K (fun x => u + f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_add_left]
  exact hK.dist_le_mul x y

theorem exists_center_motion {K : ℝ≥0} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hV : ∀ p, ContinuousOn (fun t => V t p) (Icc a b))
    (hM : ∀ t ∈ Icc a b, ∀ p, ‖V t p‖ ≤ M)
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (fun x => V t (scaledWrap l x)))
    (x ξ : Vec) :
    ∃ X : ℝ → Vec, X a = x ∧ CenterMotion l (Icc a b) V A ξ X := by
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  refine exists_window_solution (f := fun t z => A t • ξ + V t (scaledWrap l z))
    (M := U * ‖ξ‖ + M) hab (fun t ht => translated_lipschitz (hK t ht) _) ?_ ?_ x
  · intro z
    exact (hA.smul (continuousOn_const (c := ξ))).add (hV (scaledWrap l z))
  · intro t ht z
    refine (norm_add_le _ _).trans (add_le_add ?_ (hM t ht _))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hU t ht) (norm_nonneg _)

theorem CenterMotion.unique {K : ℝ≥0} (hX : CenterMotion l (Icc a b) V A ξ X)
    (hY : CenterMotion l (Icc a b) V A ξ Y)
    (hK : ∀ t ∈ Ico a b, LipschitzWith K (fun x => V t (scaledWrap l x)))
    (hinit : X a = Y a) : EqOn X Y (Icc a b) :=
  window_solution_unique (f := fun t z => A t • ξ + V t (scaledWrap l z))
    (fun t ht => translated_lipschitz (hK t ht) _) hX hY hinit

theorem CenterMotion.rotated_unique {K : ℝ≥0} (hX : CenterMotion l (Icc a b) V A ξ X)
    (g : Gamma) (hY : CenterMotion l (Icc a b) V A (rotate g ξ) Y)
    (he : ∀ t ∈ Icc a b, Equivariant (V t))
    (hK : ∀ t ∈ Ico a b, LipschitzWith K (fun x => V t (scaledWrap l x)))
    (hinit : Y a = rotate g (X a)) :
    EqOn Y (fun t => rotate g (X t)) (Icc a b) :=
  hY.unique (hX.rotated he g) hK hinit


/-- 从微分方程本身即可恢复直线像。振幅的时间参数无需单调。 -/
theorem IdealMotion.straightOn (h : IdealMotion (Icc a b) A ξ X) :
    StraightOn X (Icc a b) := by
  let W := (ℝ ∙ ξ)ᗮ
  have hker : W.starProjection ξ = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, show Wᗮ = ℝ ∙ ξ from
      Submodule.orthogonal_orthogonal _]
    exact Submodule.mem_span_singleton_self _
  have hp : ∀ t ∈ Icc a b, HasDerivWithinAt (W.starProjection ∘ X) 0 (Icc a b) t := by
    intro t ht
    have hh := W.starProjection.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
    rwa [map_smul, hker, smul_zero] at hh
  refine ⟨X a, ξ, fun t ht => ?_⟩
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : Vec)) (C := 0) hp (by simp) ha ht
  rw [zero_mul, norm_le_zero_iff, Function.comp_apply, Function.comp_apply,
    ← map_sub, Submodule.starProjection_apply_eq_zero_iff, show Wᗮ = ℝ ∙ ξ from
      Submodule.orthogonal_orthogonal _] at he
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp he
  exact ⟨s, by rw [hs, add_sub_cancel]⟩

theorem CenterMotion.drift_le (h : CenterMotion l (Icc a b) V A ξ X)
    (h₀ : IdealMotion (Icc a b) A ξ X₀) (hinit : X a = X₀ a + y)
    (hV : ∀ t ∈ Icc a b, ‖V t (scaledWrap l (X t))‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (X₀ t + y) (X t) ≤ M * (b - a) :=
  (h.drift h₀ hinit hV ht).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _)
    ((norm_nonneg _).trans (hV t ht)))

theorem CenterMotion.radius (h : CenterMotion l (Icc a b) V A ξ X)
    (h₀ : IdealMotion (Icc a b) A ξ X₀) (hinit : X a = X₀ a + y)
    (hV : ∀ t ∈ Icc a b, ‖V t (scaledWrap l (X t))‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖X t‖ ≤ ‖X₀ t‖ + ‖y‖ + M * (t - a) := by
  have hd := h.drift h₀ hinit hV ht
  rw [dist_comm, dist_eq_norm] at hd
  exact (norm_le_norm_sub_add _ (X₀ t + y)).trans
    ((add_le_add hd (norm_add_le _ _)).trans (add_comm _ _).le)

/-- 位移安放后，逐条在整个闭窗口求解中心方程。旧中心无需再移动。 -/
theorem FamilyApart.exists_centers {ι κ : Type*} {S : Finset ι} {J : ι → Finset κ}
    {a b : ι → ℝ} {a₀ b₀ : ι → κ → ℝ} {Y : κ → ℝ → Torus} {X₀ : ι → ℝ → Vec}
    {A : ι → ℝ → ℝ} {ξ y : ι → Vec} {M : ι → ℝ} {K : ι → ℝ≥0}
    {Dnew Dold dnew dold e : ℝ}
    (h : FamilyApart S J (fun i => Icc (a i) (b i)) a₀ b₀ (l * Dnew) (l * Dold)
      (fun i t => scaledWrap l (X₀ i t + y i)) Y)
    (hl : 0 < l) (hab : ∀ i ∈ S, a i ≤ b i)
    (hwin : ∀ i ∈ S, ∀ j ∈ J i, Icc (a₀ i j) (b₀ i j) ⊆ Icc (a i) (b i))
    (h₀ : ∀ i ∈ S, IdealMotion (Icc (a i) (b i)) (A i) (ξ i) (X₀ i))
    (hA : ∀ i ∈ S, ContinuousOn (A i) (Icc (a i) (b i)))
    (hV : ∀ i ∈ S, ∀ p, ContinuousOn (fun t => V t p) (Icc (a i) (b i)))
    (hM : ∀ i ∈ S, ∀ t ∈ Icc (a i) (b i), ∀ p, ‖V t p‖ ≤ M i)
    (hK : ∀ i ∈ S, ∀ t ∈ Icc (a i) (b i),
      LipschitzWith (K i) (fun x => V t (scaledWrap l x)))
    (herr : ∀ i ∈ S, M i * (b i - a i) ≤ e)
    (hnew : dnew + e + e ≤ Dnew) (hold : dold + e ≤ Dold) :
    ∃ X : ι → ℝ → Vec,
      (∀ i ∈ S, X i (a i) = X₀ i (a i) + y i ∧
        CenterMotion l (Icc (a i) (b i)) V (A i) (ξ i) (X i)) ∧
      FamilyApart S J (fun i => Icc (a i) (b i)) a₀ b₀ (l * dnew) (l * dold)
        (fun i t => scaledWrap l (X i t)) Y := by
  have hsolve (i : ι) (hi : i ∈ S) :=
    exists_center_motion (hab i hi) (hA i hi) (hV i hi) (hM i hi) (hK i hi)
      (X₀ i (a i) + y i) (ξ i)
  choose! X hinit hm using hsolve
  refine ⟨X, fun i hi => ⟨hinit i hi, hm i hi⟩, h.after_drift (e := l * e) hwin ?_ ?_ ?_⟩
  · intro i hi t ht
    refine (flatDist_scaledWrap_le hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hl.le)
    exact ((hm i hi).drift_le (h₀ i hi) (hinit i hi)
      (fun s hs => hM i hi s hs _) ht).trans (herr i hi)
  · simpa only [mul_add] using mul_le_mul_of_nonneg_left hnew hl.le
  · simpa only [mul_add] using mul_le_mul_of_nonneg_left hold hl.le


/-- 从旧步骤的空间和时间单位换到当前单位。 -/
theorem scaledWrap_smul (l σ : ℝ) (x : Vec) :
    scaledWrap l (σ • x) = scaledWrap (l * σ) x := by
  rw [scaledWrap, ← mul_smul]
  rfl

theorem CenterMotion.rescale {σ r : ℝ} {T : Set ℝ}
    (h : CenterMotion (l * σ) I V A ξ X) (ht : MapsTo (fun t => r * t) T I) :
    CenterMotion l T (fun t p => (σ * r) • V (r * t) p)
      (fun t => (σ * r) * A (r * t)) ξ (fun t => σ • X (r * t)) := by
  intro t ht'
  have htime : HasDerivWithinAt (fun s => r * s) r T t := by
    simpa using ((hasDerivAt_id' t).const_mul r).hasDerivWithinAt (s := T)
  have hd := ((h (r * t) (ht ht')).scomp t htime ht).const_smul σ
  rw [scaledWrap_smul, mul_smul, ← smul_add, mul_smul]
  exact hd

theorem rescaled_speed_bound {σ r K : ℝ} {T : Set ℝ}
    (h : ∀ s ∈ I, ∀ t ∈ I, dist (X s) (X t) ≤ K * |s - t|)
    (ht : MapsTo (fun t => r * t) T I) :
    ∀ s ∈ T, ∀ t ∈ T,
      dist (σ • X (r * s)) (σ • X (r * t)) ≤ |σ * r| * K * |s - t| := by
  intro s hs t ht'
  rw [dist_smul₀, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h _ (ht hs) _ (ht ht')) (abs_nonneg _)).trans ?_
  rw [← mul_sub, abs_mul, abs_mul, mul_left_comm K, ← mul_assoc, ← mul_assoc]

theorem rescaled_torus_speed {σ r K : ℝ} {T : Set ℝ} (hl : 0 < l)
    (h : ∀ s ∈ I, ∀ t ∈ I, dist (X s) (X t) ≤ K * |s - t|)
    (ht : MapsTo (fun t => r * t) T I) :
    TorusLipschitzOn l (|σ * r| * K) T (fun t => scaledWrap l (σ • X (r * t))) :=
  torusLipschitzOn_scaledWrap hl (rescaled_speed_bound h ht)

end CriticalNS.Rotations
