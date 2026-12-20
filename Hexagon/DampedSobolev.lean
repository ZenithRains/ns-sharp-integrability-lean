module

public import Hexagon.DampedClosure
import Mathlib.Tactic.Linarith

/-!
# 引理 3.1 的阻尼输运界

对同一组弱偏导，同时在 1 ≤ p ≤ ∞ 的范围得到精确的逐阶界及带权和估计。
使用长度不超过 k 的有序偏导，带权和常数为 ∑_{j=0}^k (3/θ)^j。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Chart Flow Set MeasureTheory PDE.Analysis.ODE
open scoped ENNReal NNReal

variable {a b s t c d θ : ℝ} {K : ℝ≥0} {k : ℕ} {S V : ℕ → ℝ}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {m : ℝ → Vec → ℝ} {g G : List Axis → Slice} {p : ℝ≥0∞}

/-- 各阶有序偏导的个数为 3 的对应次幂。 -/
theorem factor_eq (θ : ℝ) (k : ℕ) :
    factor θ k = ∑ j ∈ Finset.range (k + 1), (3 * ENNReal.ofReal (θ⁻¹)) ^ j := by
  unfold factor words
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image List.ofFn_injective.injOn]
    simp only [List.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Axis, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    rintro z hi hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, _, he⟩ := Finset.mem_image.mp hj
    exact hij (by simpa using congrArg List.length he.symm)

theorem memLp_of_weightedNorm (hd : 0 < d)
    (hfinite : weightedNorm d k p G ≠ ∞) {l : List Axis} (hl : l.length ≤ k) :
    MemLp (G l) p dx := by
  have h : ENNReal.ofReal d ^ l.length * eLpNorm (G l) p dx < ∞ :=
    (Finset.single_le_sum (fun _ _ => bot_le) (mem_words.mpr hl)).trans_lt
      (lt_top_iff_ne_top.mpr hfinite)
  by_contra hn
  have he := not_lt.mp hn
  change ∞ ≤ eLpNorm (G l) p dx at he
  rw [top_unique he, ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hd).ne')] at h
  exact lt_irrefl _ h

/-- 从同一个弱导数族读出每一个可积指数的三角估计。 -/
theorem weak_order_bound {F : Torus → Torus} {J : Torus → ℝ} {l : List Axis}
    (hp : 1 ≤ p) (hF : MeasurePreserving F dx dx) (hd : 0 ≤ d) (hθ : 0 < θ)
    (hg : ∀ j : List Axis, j.length ≤ l.length → Integrable (g j) dx)
    (hG : Integrable (G l) dx) (hJ : ∀ y, 1 ≤ J y)
    (hb : ∀ᵐ y ∂dx, J y * (θ * d) ^ l.length * ‖G l (F y)‖ ≤
      ∑ j ∈ words l.length, (θ * d) ^ j.length * ‖g j y‖) :
    ENNReal.ofReal d ^ l.length * eLpNorm (G l) p dx ≤
      ENNReal.ofReal (θ⁻¹) ^ l.length * weightedNorm (θ * d) l.length p g := by
  refine order_bound (l := l) hp hF hG.aestronglyMeasurable
    (fun j hj => (hg j hj).aestronglyMeasurable) hd hθ.le ?_
  filter_upwards [hb] with y hy
  rw [mul_assoc] at hy
  have h := (le_mul_of_one_le_left (mul_nonneg (pow_nonneg (mul_nonneg hθ.le hd) _)
    (norm_nonneg _)) (hJ y)).trans hy
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg (inv_pos.mpr hθ).le l.length)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hθ.ne'] at h'

/-- 对给定的局部导数常数序列，唯一的数值要求是交换损失不超过阻尼。
同一个输出弱导数族对所有可积指数都有效。 -/
theorem advect_sobolev (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b))
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (Du r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hd : 0 < d) (hc : 0 ≤ c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (hcost : cost c θ S V k ≤ c)
    (hmaj : ∀ r ∈ Icc s t, ∀ x, MajorizedAt d k S V (u r) (m r) x)
    (hg : ∀ l : List Axis, l.length ≤ k → Integrable (g l) dx)
    (hD : ∀ l : List Axis, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ G : List Axis → Slice, G [] = advect u (fun r y => c * m r y) a b t s (g []) ∧
      (∀ l : List Axis, l.length < k → ∀ j, WeakPartial j (G l) (G (j :: l))) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        (∀ l : List Axis, l.length ≤ k →
          ENNReal.ofReal d ^ l.length * eLpNorm (G l) p dx ≤
            ENNReal.ofReal (θ⁻¹) ^ l.length * weightedNorm (θ * d) l.length p g) ∧
        weightedNorm d k p G ≤ factor θ k * weightedNorm d k p g ∧
        ((∀ l : List Axis, l.length ≤ k → MemLp (g l) p dx) →
          ∀ l : List Axis, l.length ≤ k → MemLp (G l) p dx) := by
  obtain ⟨G, h0, hG, hGD, hdec⟩ :=
    advect_weak_decay hv hu hm hp hq htr hs ht hst hd hc hθ hθ1 hS hV hcost hmaj hg hD
  refine ⟨G, h0, hGD, ?_⟩
  intro p hp'
  have hb (l : List Axis) (hl : l.length ≤ k) :
      ENNReal.ofReal d ^ l.length * eLpNorm (G l) p dx ≤
        ENNReal.ofReal (θ⁻¹) ^ l.length * weightedNorm (θ * d) l.length p g := by
    refine weak_order_bound hp' (measurePreserving_torusFlow hv hp htr hs ht) hd.le hθ
      (fun j hj => hg j (hj.trans hl)) (hG l hl) ?_ (hdec l hl)
    intro y
    have hcost' := (cost_mono hc hθ.le hS hV hl).trans hcost
    exact Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hcost')
      (intervalIntegral.integral_nonneg hst fun r hr => (hmaj r hr _).nonneg))
  have hsum := weightedNorm_le_of_orders hd.le hθ1 hb
  refine ⟨hb, hsum, fun hgp _ hl => memLp_of_weightedNorm hd ?_ hl⟩
  exact (hsum.trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top (factor_ne_top θ k) (weightedNorm_ne_top d hgp)))).ne


/-- 给定包络与漂移分别在前六阶的通用常数，固定阻尼系数。 -/
def star (A D : ℝ) : ℝ := max 1 (126 * (A + 3 * D))

theorem one_le_star (A D : ℝ) : 1 ≤ star A D := le_max_left _ _

theorem star_reserve {A D : ℝ} (hk : k ≤ 6) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hS : ∀ j < k, S j ≤ A) (hV : ∀ j < k, V j ≤ D) :
    star A D / 2 ≤ star A D - cost (star A D) (star A D)⁻¹ S V k :=
  half_reserve hk (one_le_star A D) (le_max_right _ _) hA hD hS hV

/-- 引理 3.1。给定逐阶包络界和漂移界，用同一个阻尼系数处理 k ≤ 6 的
每一阶。对数据的弱导数仅要求逐阶积分恒等式和原本的 Lᵖ 可积性。 -/
theorem damped_transport {A D : ℝ}
    (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hm : SpatiallySmooth m (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn m (Icc a b))
    (htr : ∀ r ∈ Icc a b, ∀ x, LinearMap.trace ℝ Vec (Du r x).toLinearMap = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hd : 0 < d) (hk : k ≤ 6) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (hSA : ∀ j < k, S j ≤ A) (hVD : ∀ j < k, V j ≤ D)
    (hmaj : ∀ r ∈ Icc s t, ∀ x, MajorizedAt d k S V (u r) (m r) x)
    (hp' : 1 ≤ p) (hg : ∀ l : List Axis, l.length ≤ k → MemLp (g l) p dx)
    (hweak : ∀ l : List Axis, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ G : List Axis → Slice, G [] = advect u (fun r y => star A D * m r y) a b t s (g []) ∧
      (∀ l : List Axis, l.length ≤ k → MemLp (G l) p dx) ∧
      (∀ l : List Axis, l.length < k → ∀ j, WeakPartial j (G l) (G (j :: l))) ∧
      weightedNorm d k p G ≤
        (∑ j ∈ Finset.range (k + 1), (3 * ENNReal.ofReal (star A D)) ^ j) *
          weightedNorm d k p g := by
  have hc : 0 < star A D := lt_of_lt_of_le zero_lt_one (one_le_star A D)
  have hcost := star_reserve hk hA hD hSA hVD
  obtain ⟨G, h0, hGD, hbound⟩ := advect_sobolev hv hu hm hp hq htr hs ht hst hd hc.le
    (inv_pos.mpr hc) (inv_le_one_of_one_le₀ (one_le_star A D)) hS hV (by linarith)
    hmaj (fun l hl => (hg l hl).integrable hp') hweak
  have h := hbound p hp'
  refine ⟨G, h0, h.2.2 hg, hGD, ?_⟩
  simpa only [factor_eq, inv_inv] using h.2.1

end Hexagon.Damped
