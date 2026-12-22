module

public import CriticalNS.Vortex.DampedSplit
public import CriticalNS.Transport.HeatStress
public import CriticalNS.Foundation.SobolevApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 粗细漂移分解

对均值为零的光滑输入，完整二进和及其各阶导数由低通再生在 L¹ 中收敛。
由此只需求有限个短波带的和，不需假设无穷频带展开逐点收敛。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory Filter
open scoped Real Topology

variable {L r B : ℝ} {v : Slice}

def priorBand (L : ℝ) (i : ℕ) (v : Slice) : Slice :=
  vectorMultiplier (bandSymbol (wavelength L i / L)) v

def coarseVelocity (L r : ℝ) (v : Slice) : Slice :=
  ∑ i ∈ retained L r, priorBand L i v

def fineVelocity (L r : ℝ) (v : Slice) : Slice := v - coarseVelocity L r v

def physicalPartial (L : ℝ) (l : List Axis) (v : Slice) : Slice :=
  (L ^ l.length)⁻¹ • partialsSlice l v

theorem coarseDrift_apply (L r : ℝ) (V : Velocity) (t : ℝ) (x : Vec) :
    coarseDrift L (retained L r) (wavelength L) V t x =
      L⁻¹ • coarseVelocity L r (V t) (wrap x) := by
  simp only [coarseDrift, bandDrift, drift, velocityBand, coarseVelocity, priorBand,
    Finset.sum_apply, Finset.smul_sum]

theorem smooth_oldBand (hL : 0 < L) (i : ℕ) (v : Slice) : SmoothSlice (priorBand L i v) :=
  (finite_bandSymbol (div_pos (wavelength_pos hL i) hL)).smooth_vector v

theorem smooth_coarse (hL : 0 < L) (r : ℝ) (v : Slice) : SmoothSlice (coarseVelocity L r v) :=
  smoothSlice_sum _ (fun i _ => smooth_oldBand hL i v)

theorem smooth_fine (hL : 0 < L) (r : ℝ) (hv : SmoothSlice v) :
    SmoothSlice (fineVelocity L r v) := hv.sub (smooth_coarse hL r v)

theorem physicalPartial_sum {ι : Type} {J : Finset ι} {u : ι → Slice}
    (hu : ∀ i ∈ J, SmoothSlice (u i)) (L : ℝ) (l : List Axis) :
    physicalPartial L l (∑ i ∈ J, u i) = ∑ i ∈ J, physicalPartial L l (u i) := by
  rw [← Finset.sum_coe_sort J, ← Finset.sum_coe_sort J, physicalPartial,
    partialsSlice_sum (V := fun i : J => u i) (fun i => hu i i.property), Finset.smul_sum]
  rfl

theorem physicalPartial_sub {f g : Slice} (hf : SmoothSlice f) (hg : SmoothSlice g)
    (L : ℝ) (l : List Axis) :
    physicalPartial L l (f - g) = physicalPartial L l f - physicalPartial L l g := by
  rw [physicalPartial, partialsSlice_sub hf hg, smul_sub]
  rfl

theorem band_prefix (hL : 0 < L) (v : Slice) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), priorBand L i v =
      vectorMultiplier (lowPassSymbol ((2 : ℝ) ^ n)⁻¹) v := by
  rw [dyadicVector (r := ((2 : ℝ)^n)⁻¹) (by positivity) (n := n) (mul_inv_cancel₀ (by positivity)),
    ← Finset.sum_range_reflect (fun i => priorBand L i v)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [priorBand, wavelength, Nat.add_sub_cancel, pow_sub₀ _ (by norm_num) hin]
  congr 2
  field_simp

theorem partials_multiplier {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (hv : SmoothSlice v) (l : List Axis) :
    partialsSlice l (vectorMultiplier m v) = vectorMultiplier m (partialsSlice l v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [partialsSlice_cons, ih, ← hm.vector_partialSlice (smooth_partialsSlice hv l)]
    rfl

theorem partials_mean_zero (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0)
    (l : List Axis) : (∫ x, partialsSlice l v x ∂dx) = 0 := by
  cases l with
  | nil => exact hz
  | cons j l => exact integral_partialSlice (smooth_partialsSlice hv l) j

theorem physicalPartial_prefix (hL : 0 < L) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) (l : List Axis) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), physicalPartial L l (priorBand L i v) =
      (L ^ l.length)⁻¹ • vectorMultiplier (lowSymbol ((2 : ℝ) ^ n)⁻¹) (partialsSlice l v) := by
  have hr : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [← physicalPartial_sum (u := fun i => priorBand L i v) (fun i _ => smooth_oldBand hL i v),
    band_prefix hL, physicalPartial, partials_multiplier (finite_lowPassSymbol hr) hv,
    vector_lowPass_of_mean_zero hr (smooth_partialsSlice hv l).integrable
      (partials_mean_zero hv hz l)]

/-- 以物理 L¹ 计，高阶导数也由完整的二进和收敛到原导数。 -/
theorem physicalPartial_limit (hL : 0 < L) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) (l : List Axis) :
    Tendsto (fun n => physicalL1 L
      ((∑ i ∈ Finset.range (n+1), physicalPartial L l (priorBand L i v)) -
        physicalPartial L l v)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h := tendsto_integral_norm_low_sub (smooth_partialsSlice hv l).integrable
    (fun n => by positivity) ht
  simp_rw [physicalPartial_prefix hL hv hz, physicalPartial, ← smul_sub, physicalL1,
    Pi.smul_apply, norm_smul, integral_const_mul, Pi.sub_apply]
  simpa only [mul_zero] using
    (h.const_mul ‖(L ^ l.length)⁻¹‖).const_mul (L ^ 3)

/-- 在物理 L¹ 中对有限和取三角不等式。 -/
theorem physicalL1_sum_le {J : Finset ℕ} {f : ℕ → Slice}
    (hL : 0 < L) (hf : ∀ i ∈ J, Integrable (f i) dx) :
    physicalL1 L (∑ i ∈ J, f i) ≤ ∑ i ∈ J, physicalL1 L (f i) := by
  unfold physicalL1
  rw [← Finset.mul_sum, ← integral_finsetSum J (fun i hi => (hf i hi).norm)]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (integrable_finsetSum J (fun i hi => (hf i hi).norm))
    (.of_forall fun x => ?_)) (pow_pos hL _).le
  simp only [Finset.sum_apply]
  exact norm_sum_le _ _

theorem physicalL1_sub_le (hL : 0 < L) {f g h : Slice}
    (hf : Integrable f dx) (hg : Integrable g dx) (hh : Integrable h dx) :
    physicalL1 L (f - g) ≤ physicalL1 L (h - f) + physicalL1 L (h - g) := by
  unfold physicalL1
  rw [← mul_add, ← integral_add (hh.sub hf).norm (hh.sub hg).norm]
  refine mul_le_mul_of_nonneg_left (integral_mono (hf.sub hg).norm
    ((hh.sub hf).norm.add (hh.sub hg).norm) (fun x => ?_)) (pow_pos hL _).le
  simp only [Pi.sub_apply]
  rw [norm_sub_rev (h x) (f x)]
  simpa only [dist_eq_norm] using dist_triangle (f x) (h x) (g x)

theorem physicalPartial_integrable (hv : SmoothSlice v) (L : ℝ) (l : List Axis) :
    Integrable (physicalPartial L l v) dx :=
  ((smooth_partialsSlice hv l).smul _).integrable

/-- 任意有限短波和的共同上界控制补项。 -/
theorem physicalPartial_tail (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) (l : List Axis) {C : ℝ}
    (hb : ∀ J : Finset ℕ, (∀ i ∈ J, wavelength L i < r) →
      (∑ i ∈ J, physicalL1 L (physicalPartial L l (priorBand L i v))) ≤ C) :
    physicalL1 L (physicalPartial L l (fineVelocity L r v)) ≤ C := by
  let f (i : ℕ) := physicalPartial L l (priorBand L i v)
  have hi (i : ℕ) : Integrable (f i) dx :=
    physicalPartial_integrable (smooth_oldBand hL i v) L l
  have hsum (J : Finset ℕ) : Integrable (∑ i ∈ J, f i) dx :=
    integrable_finsetSum' J fun i _ => hi i
  have hlim := (physicalPartial_limit hL hv hz l).add_const C
  rw [zero_add] at hlim
  rw [fineVelocity, physicalPartial_sub hv (smooth_coarse hL r v), coarseVelocity,
    physicalPartial_sum (u := fun i => priorBand L i v) (fun i _ => smooth_oldBand hL i v)]
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop ((retained L r).sup id)] with n hn
  let I := Finset.range (n+1)
  have hsub : retained L r ⊆ I := (retained L r).subset_range_sup_succ.trans
    (Finset.range_mono (Nat.succ_le_succ hn))
  refine (physicalL1_sub_le hL (physicalPartial_integrable hv L l)
    (hsum (retained L r)) (hsum I)).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_sdiff_eq_sub hsub]
  refine (physicalL1_sum_le hL (fun i _ => hi i)).trans (hb _ (fun i hi => ?_))
  exact lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hi).2 ((mem_retained hr).mpr h))

@[simp] theorem physicalPartial_nil (L : ℝ) (v : Slice) : physicalPartial L [] v = v := by
  simp [physicalPartial]

theorem fine_L1 (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    physicalL1 L (fineVelocity L r v) ≤
      4/3 * kernelMoment (greenProfile bandProfile) 0 * Real.sqrt B * r ^ 2 := by
  rw [← physicalPartial_nil L (fineVelocity L r v)]
  refine physicalPartial_tail hL hr hv hz [] (fun J hJ => ?_)
  simp only [physicalPartial_nil]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ J) =>
    priorBand_L1 (wavelength_pos hL i) hL hv hΔ)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (sum_wavelength_sq hL (J := J) fun i hi => (hJ i hi).le)
    (mul_nonneg (kernelMoment_nonneg _ _) (Real.sqrt_nonneg _))).trans_eq (by ring)

theorem fine_gradient_L1 (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (j : Axis) :
    physicalL1 L (physicalPartial L [j] (fineVelocity L r v)) ≤
      2 * kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0 * Real.sqrt B * r := by
  let C := kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0
  have hc : 0 ≤ C := kernelMoment_nonneg _ _
  have hband (i : ℕ) : physicalL1 L (physicalPartial L [j] (priorBand L i v)) ≤
      C * Real.sqrt B * wavelength L i := by
    have hw := wavelength_pos hL i
    have h := priorBand_partials_L1 hw hL hv [j]
    refine h.trans ?_
    change C * _ * wavelength L i ^ 2 / wavelength L i ^ 1 ≤ _
    rw [pow_one, mul_div_assoc, sq, mul_div_cancel_right₀ _ hw.ne']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hc) hw.le
  refine physicalPartial_tail hL hr hv hz [j] (fun J hJ => ?_)
  refine (Finset.sum_le_sum fun i (_ : i ∈ J) => hband i).trans ?_
  rw [← Finset.mul_sum]
  have hs := sum_geometric_falling (by norm_num : (1 : ℝ) < 2)
    (fun i => (wavelength_pos hL i).le)
    (fun i => by rw [wavelength_succ]; ring) hr.le (J := J) (fun i hi => (hJ i hi).le)
  exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hc (Real.sqrt_nonneg _))).trans_eq
    (by unfold C; ring)

theorem sum_retained_inv_pow (hL : 0 < L) (hr : 0 < r) (n : ℕ) :
    ∑ i ∈ retained L r, ((wavelength L i) ^ (n+1))⁻¹ ≤
      (2 ^ (n+1) / (2 ^ (n+1) - 1)) * (r ^ (n+1))⁻¹ := by
  refine sum_geometric_rising (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))
    (fun i => (inv_pos.mpr (pow_pos (wavelength_pos hL i) _)).le)
    ?_ (inv_pos.mpr (pow_pos hr _)).le ?_
  · intro i
    rw [wavelength_succ, div_pow, inv_div, div_eq_mul_inv]
  · exact fun i hi => inv_anti₀ (pow_pos hr _)
      (pow_le_pow_left₀ hr.le ((mem_retained hr).mp hi) _)

/-- 第 j 阶保留 j+1 个 r 的负幂及真实几何常数。 -/
theorem coarse_LInf (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B)
    (l : List Axis) (x : Torus) :
    ‖physicalPartial L l (coarseVelocity L r v) x‖ ≤
      (2 ^ (l.length - 2 + (2 - l.length)) * (3/π)^3 * Real.sqrt B) *
        (2 ^ (l.length + 1) / (2 ^ (l.length + 1) - 1) * (r ^ (l.length + 1))⁻¹) := by
  let C : ℝ := 2 ^ (l.length - 2 + (2 - l.length)) * (3/π)^3
  have hc : 0 ≤ C := by unfold C; positivity
  have hband (i : ℕ) : ‖physicalPartial L l (priorBand L i v) x‖ ≤
      C * Real.sqrt B * (wavelength L i ^ (l.length + 1))⁻¹ := by
    have hw := wavelength_pos hL i
    refine (priorBand_partials_LInf hw hL hv l x).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hc) (by positivity)
  rw [coarseVelocity, physicalPartial_sum (u := fun i => priorBand L i v)
    (fun i _ => smooth_oldBand hL i v), Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hband i).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_retained_inv_pow hL hr l.length)
    (mul_nonneg hc (Real.sqrt_nonneg _))

/-- 物理梯度按三个方向的模求和，零阶常数八，单方向梯度常数 8/3。 -/
theorem coarse_value_gradient (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (x : Torus) :
    ‖coarseVelocity L r v x‖ +
      r * (∑ j : Axis, ‖physicalPartial L [j] (coarseVelocity L r v) x‖) ≤
      16 * (3/π)^3 * Real.sqrt B / r := by
  have h₀ := coarse_LInf hL hr hv hΔ [] x
  rw [physicalPartial_nil] at h₀
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => coarse_LInf hL hr hv hΔ [j] x)
  refine (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hr.le)).trans_eq ?_
  simp only [List.length_cons, List.length_nil, Finset.sum_const, Finset.card_univ,
    Axis, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  field_simp
  ring

def fineConstant : ℝ :=
  4/3 * kernelMoment (greenProfile bandProfile) 0 +
    ∑ j : Axis, 2 * kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0

theorem fineConstant_nonneg : 0 ≤ fineConstant :=
  add_nonneg (mul_nonneg (by norm_num) (kernelMoment_nonneg _ _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (kernelMoment_nonneg _ _))

theorem fine_value_gradient (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    physicalL1 L (fineVelocity L r v) +
      r * (∑ j : Axis, physicalL1 L (physicalPartial L [j] (fineVelocity L r v))) ≤
      fineConstant * Real.sqrt B * r ^ 2 := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => fine_gradient_L1 hL hr hv hz hΔ j)
  refine (add_le_add (fine_L1 hL hr hv hz hΔ) (mul_le_mul_of_nonneg_left h₁ hr.le)).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, fineConstant]
  ring

end CriticalNS.Damped
