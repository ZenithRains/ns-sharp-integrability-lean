module

public import CriticalNS.Vortex.JetCommutator
public import CriticalNS.Transport.DampedNorm
import Mathlib.Tactic.Ring

/-! 第三节。逐个有序偏导的扩散交换界，保留物理体积和导数的量纲。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart Fourier
open scoped ContDiff ENNReal NNReal

variable {u : ℝ → Vec → Vec} {M : ℝ → Vec → ℝ} {a b t d c : ℝ}
  {f : Slice} {S V : ℕ → ℝ} {k : ℕ} {p : ℝ≥0∞}

/-- 先按坐标估计再作有限维三角不等式，不产生附加的速度维数因子。 -/
theorem diffusion_pointwise (hu : ContDiff ℝ ∞ (u t)) (hM : ContDiff ℝ ∞ (M t))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn M (Icc a b)) (ht : t ∈ Icc a b)
    (hf : SmoothSlice f) (hd : 0 ≤ d) (hc : 0 ≤ c) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (x : Torus) (hmaj : MajorizedAt d k S V (u t) (M t) (rep x))
    {l : List Axis} (hl : 2 + l.length ≤ k) :
    (d ^ 2 * d ^ l.length) *
      ‖partialsSlice l (diffusionCommutator u (fun r y => c * M r y) t f) x‖ ≤
      diffusionLoss c S V l.length *
        ∑ j ∈ words (2 + l.length), d ^ j.length * ‖M t (rep x) • partialsSlice j f x‖ := by
  let κ (r : ℝ) (y : Vec) := c * M r y
  let C := diffusionLoss c S V l.length
  have hC : 0 ≤ C := diffusionLoss_nonneg hc hS hV _
  have hκ : ContDiff ℝ ∞ (κ t) := contDiff_const.mul hM
  let U (j : List Axis) := d ^ j.length • partialsSlice j f x
  let Z := diffusionCommutator u κ t f
  let z := (d ^ 2 * d ^ l.length) • partialsSlice l Z x
  let W (j : List Axis) := C • (M t (rep x) • U j)
  have h (i : Axis) : |z i| ≤ ∑ j ∈ words (2 + l.length), |W j i| := by
    let F (y : Vec) := f (wrap y) i
    have hF : ContDiff ℝ ∞ F := smooth_wrap (hf i)
    have hB (p : List Axis) (hp' : p.length ≤ 2 + l.length) :
        |jet d p F (rep x)| ≤ ∑ j ∈ words (2 + l.length), |U j i| := by
      rw [jet_wrap (g := fun y => f y i) (fun _ => rfl) hF, wrap_rep]
      refine le_trans (b := |U p i|) ?_
        (Finset.single_le_sum (fun j _ => abs_nonneg (U j i)) (mem_words.mpr hp'))
      simp only [U, PiLp.smul_apply, smul_eq_mul, partialsSlice_apply, le_refl]
    have hD : ContDiff ℝ ∞ (laplace (generator u κ t F) - generator u κ t (laplace F)) :=
      (smooth_laplace (smooth_generator hu hκ hF)).sub (smooth_generator hu hκ (smooth_laplace hF))
    have hb := hmaj.jet_diffusion hu hM hF hc l hl hB
    rw [jet_wrap (g := fun y => Z y i)
      (G := laplace (generator u (fun r y => c * M r y) t F) -
        generator u (fun r y => c * M r y) t (laplace F))
      (diffusionCommutator_lift (f := f) hu hκ hp (hq.scaled c) ht i (fun _ => rfl) hF)
      hD, wrap_rep] at hb
    change |((d ^ 2 * d ^ l.length) • partialsSlice l Z x) i| ≤ _
    rw [PiLp.smul_apply, smul_eq_mul, partialsSlice_apply, mul_assoc, abs_mul,
      abs_of_nonneg (sq_nonneg d)]
    refine hb.trans_eq ?_
    simp only [W, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC,
      abs_of_nonneg hmaj.nonneg, mul_assoc, Finset.mul_sum, C]
  have hb := norm_le_sum_of_coords (U := W) (z := z) h
  simpa only [z, W, U, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC,
    abs_of_nonneg (pow_nonneg hd _), abs_of_nonneg (mul_nonneg (sq_nonneg d) (pow_nonneg hd _)),
    mul_assoc, mul_left_comm (|M t (rep x)|), ← Finset.mul_sum] using hb

/-- 保留被估计的具体偏导 l。输入只取至 2+|l| 阶。 -/
theorem diffusion_order_bound (hu : SpatiallySmooth u (Icc a b))
    (hM : SpatiallySmooth M (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn M (Icc a b)) (ht : t ∈ Icc a b)
    (hf : SmoothSlice f) (hd : 0 ≤ d) (hc : 0 ≤ c) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hmaj : ∀ x, MajorizedAt d k S V (u t) (M t) x)
    {l : List Axis} (hl : 2 + l.length ≤ k) (hp' : 1 ≤ p) :
    ENNReal.ofReal d ^ 2 * (ENNReal.ofReal d ^ l.length *
      eLpNorm (partialsSlice l (diffusionCommutator u (fun r y => c * M r y) t f)) p dx) ≤
      ENNReal.ofReal (diffusionLoss c S V l.length) *
        weightedNorm d (2 + l.length) p (fun j x => M t (rep x) • partialsSlice j f x) := by
  have hD := smooth_diffusionCommutator hu (hM.scaled c) hp (hq.scaled c) ht hf
  have hg (j : List Axis) :
      AEStronglyMeasurable (fun x => M t (rep x) • partialsSlice j f x) dx :=
    (((hM.slice ht).continuous.measurable.comp rep_preserving.measurable).aestronglyMeasurable).smul
      (smooth_partialsSlice hf j).continuous.aestronglyMeasurable
  have h := transfer_bound hp' (MeasurePreserving.id dx)
    (smooth_partialsSlice hD l).continuous.aestronglyMeasurable
    (J := words (2 + l.length)) (g := fun j x => M t (rep x) • partialsSlice j f x)
    (fun j _ => hg j) (mul_nonneg (sq_nonneg d) (pow_nonneg hd l.length))
    (diffusionLoss_nonneg hc hS hV l.length) (C := fun j => d ^ j.length)
    (fun _ _ => pow_nonneg hd _) (.of_forall fun x =>
      diffusion_pointwise (hu.slice ht) (hM.slice ht) hp hq ht hf hd hc hS hV x (hmaj _) hl)
  simpa only [ENNReal.ofReal_mul (sq_nonneg d), ENNReal.ofReal_pow hd, mul_assoc, weightedNorm]
    using h

/-- 对长度不超过 n 的所有有序偏导求和。常数不依赖 p 和时间窗。 -/
theorem diffusion_weighted_bound (hu : SpatiallySmooth u (Icc a b))
    (hM : SpatiallySmooth M (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn M (Icc a b)) (ht : t ∈ Icc a b)
    (hf : SmoothSlice f) (hd : 0 ≤ d) (hc : 0 ≤ c) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hmaj : ∀ x, MajorizedAt d k S V (u t) (M t) x)
    {n : ℕ} (hn : 2 + n ≤ k) (hp' : 1 ≤ p) :
    ENNReal.ofReal d ^ 2 * weightedNorm d n p
      (fun l => partialsSlice l (diffusionCommutator u (fun r y => c * M r y) t f)) ≤
      (∑ l ∈ words n, ENNReal.ofReal (diffusionLoss c S V l.length)) *
        weightedNorm d (2 + n) p (fun j x => M t (rep x) • partialsSlice j f x) := by
  rw [weightedNorm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have he := Nat.add_le_add_left (mem_words.mp hl) 2
  exact (diffusion_order_bound hu hM hp hq ht hf hd hc hS hV hmaj
    (l := l) (he.trans hn) hp').trans (mul_le_mul_right (weightedNorm_mono le_rfl he) _)

/-- 真实坐标下单项 L¹ 范数。函数写在单位环面，L³ 恢复物理体积。 -/
theorem weighted_order_physical {g : Slice} (hg : Integrable g dx)
    {L : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d) (m : ℕ) :
    ENNReal.ofReal L ^ 3 * (ENNReal.ofReal d ^ m * eLpNorm g 1 dx) =
      ENNReal.ofReal (L ^ 3 * ∫ y, ‖d ^ m • g y‖ ∂dx) := by
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd _), integral_const_mul,
    ENNReal.ofReal_mul (pow_nonneg hL 3), ENNReal.ofReal_mul (pow_nonneg hd _),
    ENNReal.ofReal_pow hL, ENNReal.ofReal_pow hd,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hg]

/-- 直接接受物理配对的逐项实数上界。M 不包含阻尼系数 c。 -/
theorem weightedNorm_pairing {L : ℝ} {m : Torus → ℝ} (hm : Continuous m)
    (hf : SmoothSlice f) (hL : 0 ≤ L) (hd : 0 ≤ d)
    {A : List Axis → ℝ}
    (hp : ∀ l : List Axis, l.length ≤ k →
      L ^ 3 * (∫ x, ‖m x • (d ^ l.length • partialsSlice l f x)‖ ∂dx) ≤ A l) :
    ENNReal.ofReal L ^ 3 * weightedNorm d k 1 (fun l x => m x • partialsSlice l f x) ≤
      ∑ l ∈ words k, ENNReal.ofReal (A l) := by
  rw [weightedNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hg : Integrable (fun x => m x • partialsSlice l f x) dx :=
    (hm.smul (smooth_partialsSlice hf l).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [weighted_order_physical hg hL hd]
  apply ENNReal.ofReal_le_ofReal
  simpa only [smul_comm (m _) (d ^ l.length)] using hp l (mem_words.mp hl)

private theorem sum_integral_pairing {ι : Type*} {J : Finset ι} {A : ι → ℝ}
    {g : Torus → ℝ} {F : ι → Torus → ℝ} {L R C : ℝ}
    (hg : Integrable g dx) (hF : ∀ j ∈ J, Integrable (F j) dx)
    (hpt : ∀ x, R * g x ≤ C * ∑ j ∈ J, F j x)
    (hpair : ∀ j ∈ J, L * (∫ x, F j x ∂dx) ≤ A j) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    R * (L * ∫ x, g x ∂dx) ≤ C * ∑ j ∈ J, A j := by
  have hi := integral_mono (hg.const_mul R) ((integrable_finsetSum _ hF).const_mul C) hpt
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hF] at hi
  have hb := mul_le_mul_of_nonneg_left hi hL
  rw [mul_left_comm L R, mul_left_comm L C, Finset.mul_sum] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) hC)

/-- 物理尺度 d 和周期 L。左侧的 (d/L)² 正是 d² 与物理拉普拉斯因子 L⁻² 的乘积。
右侧逐个保留至 2+|l| 阶的配对成本，避免在带数或时间上取额外上确界。 -/
theorem diffusion_order_pairing {L : ℝ} (hL : 0 < L) (hd : 0 ≤ d)
    (hu : SpatiallySmooth u (Icc a b)) (hM : SpatiallySmooth M (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn M (Icc a b)) (ht : t ∈ Icc a b)
    (hf : SmoothSlice f) (hc : 0 ≤ c) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hmaj : ∀ x, MajorizedAt (d / L) k S V (u t) (M t) x)
    {l : List Axis} (hl : 2 + l.length ≤ k) {A : List Axis → ℝ}
    (hpair : ∀ j : List Axis, j.length ≤ 2 + l.length →
      L ^ 3 * (∫ x, ‖M t (rep x) • ((d / L) ^ j.length • partialsSlice j f x)‖ ∂dx) ≤ A j) :
    (d / L) ^ 2 * (L ^ 3 * (∫ x, ‖(d / L) ^ l.length •
      partialsSlice l (diffusionCommutator u (fun r y => c * M r y) t f) x‖ ∂dx)) ≤
      diffusionLoss c S V l.length * ∑ j ∈ words (2 + l.length), A j := by
  let D := diffusionCommutator u (fun r y => c * M r y) t f
  let g (x : Torus) := ‖(d / L) ^ l.length • partialsSlice l D x‖
  let F (j : List Axis) (x : Torus) :=
    ‖M t (rep x) • ((d / L) ^ j.length • partialsSlice j f x)‖
  let C := diffusionLoss c S V l.length
  have hr := div_nonneg hd hL.le
  have hD : SmoothSlice D := smooth_diffusionCommutator hu (hM.scaled c) hp (hq.scaled c) ht hf
  have hmc : SmoothScalar (fun x => M t (rep x)) :=
    contDiff_of_lift (f := fun x => M t (rep x)) (fun z => periodic_rep (hq t ht) z) (hM.slice ht)
  have hg : Integrable g dx :=
    ((smooth_partialsSlice hD l).continuous.const_smul ((d / L) ^ l.length)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF (j : List Axis) (_ : j ∈ words (2 + l.length)) : Integrable (F j) dx :=
    (hmc.continuous.smul ((smooth_partialsSlice hf j).continuous.const_smul ((d / L)^j.length))).norm
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt (x : Torus) :
      (d / L) ^ 2 * g x ≤ C * ∑ j ∈ words (2 + l.length), F j x := by
    have h := diffusion_pointwise (hu.slice ht) (hM.slice ht) hp hq ht hf hr hc hS hV x (hmaj _) hl
    simpa only [g, C, D, F, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr _), mul_assoc,
      mul_left_comm (|M t (rep x)|)] using h
  exact sum_integral_pairing (J := words (2 + l.length)) (A := A) hg hF hpt
    (fun j hj => hpair j (mem_words.mp hj)) (pow_nonneg hL.le 3) (diffusionLoss_nonneg hc hS hV _)

end CriticalNS.Damped
