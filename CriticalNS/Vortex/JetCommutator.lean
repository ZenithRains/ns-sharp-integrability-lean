module

public import CriticalNS.Vortex.TransportTorus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! 第三节。通过同一个有序偏导交换余项控制 [Δ,B]，保留各阶常数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set Chart Fourier Hill ContinuousLinearMap
open scoped ContDiff NNReal

variable {u : ℝ → Vec → Vec} {κ : ℝ → Vec → ℝ} {t : ℝ} {f : Vec → ℝ}

theorem step_generator (hu : ContDiff ℝ ∞ (u t)) (hκ : ContDiff ℝ ∞ (κ t))
    (hf : ContDiff ℝ ∞ f) (w : ℝ) (i : Axis) :
    step w i (generator u κ t f) =
      generator u κ t (step w i f) + step w i (κ t) * f +
        ∑ j : Axis, step 1 i (fun y => u t y j) * step w j f := by
  funext x
  let A := fun y => fderiv ℝ f y (u t y)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (show ContDiff ℝ ∞ (fderiv ℝ f) from hf.fderiv_right (by simp)).differentiable (by simp) x
  have hu' := hu.differentiable (by simp) x
  have hA : ContDiff ℝ ∞ A := (hf.fderiv_right (by simp)).clm_apply hu
  have hM := (hκ.mul hf)
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have ha : step w i A x =
      fderiv ℝ (step w i f) x (u t x) +
        ∑ j : Axis, step 1 i (fun y => u t y j) x * step w j f x := by
    rw [← coordinate_contraction hu'.hasFDerivAt f w i]
    unfold step A
    have hconst : DifferentiableAt ℝ (fun _ : Vec => axis i) x := differentiableAt_const _
    rw [fderiv_clm_apply hD hu', fderiv_const_mul (hD.clm_apply hconst),
      fderiv_clm_apply hD hconst]
    simp only [add_apply, comp_apply, flip_apply, fderiv_const_apply, zero_apply, map_zero,
      zero_add, smul_apply, smul_eq_mul, hsym.eq (axis i) (u t x)]
    ring
  have hgen : generator u κ t f = A + (κ t * f) := rfl
  rw [hgen, show step w i (A + (κ t * f)) = step w i A + step w i (κ t * f) from
      jet_add (f := A) (g := κ t * f) hA hM w [i],
    step_mul hκ hf]
  simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, ha, generator]
  ring

/-- 余项精确等于 B 与加权空间导数的交换子。无需假设 f 满足输运方程。 -/
theorem remainder_eq_commutator (hu : ContDiff ℝ ∞ (u t)) (hκ : ContDiff ℝ ∞ (κ t))
    (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) :
    remainder w (u t) (κ t) f l =
      generator u κ t (jet w l f) - jet w l (generator u κ t f) := by
  induction l with
  | nil => simp [remainder]
  | cons i l ih =>
    have h₁ := smooth_generator hu hκ (smooth_jet hf w l)
    have h₂ := smooth_jet (smooth_generator hu hκ hf) w l
    have hs : step w i (generator u κ t (jet w l f) - jet w l (generator u κ t f)) =
        step w i (generator u κ t (jet w l f)) - step w i (jet w l (generator u κ t f)) :=
      jet_sub h₁ h₂ w [i]
    rw [remainder, ih, hs, step_generator hu hκ (smooth_jet hf w l)]
    simp only [jet_cons]
    abel

theorem generator_const_mul (hf : ContDiff ℝ ∞ f) (u : ℝ → Vec → Vec)
    (κ : ℝ → Vec → ℝ) (t c : ℝ) :
    generator u κ t (fun y => c * f y) = fun x => c * generator u κ t f x := by
  funext x
  rw [generator, generator, fderiv_const_mul (hf.differentiable (by simp) x),
    smul_apply, smul_eq_mul]
  ring

theorem generator_sum {ι : Type*} {p : Finset ι} {F : ι → Vec → ℝ}
    (hF : ∀ j ∈ p, ContDiff ℝ ∞ (F j)) (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (t : ℝ) :
    generator u κ t (∑ j ∈ p, F j) = ∑ j ∈ p, generator u κ t (F j) := by
  funext x
  simp only [generator, fderiv_sum (fun j hj => (hF j hj).differentiable (by simp) x),
    sum_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_add_distrib]

/-- 三个二阶余项之和精确给出 −w²[Δ,B]。 -/
theorem sum_second_remainder (hu : ContDiff ℝ ∞ (u t)) (hκ : ContDiff ℝ ∞ (κ t))
    (hf : ContDiff ℝ ∞ f) (w : ℝ) :
    (∑ i : Axis, remainder w (u t) (κ t) f [i, i]) =
      fun x => -(w ^ 2) * ((laplace (generator u κ t f) - generator u κ t (laplace f)) x) := by
  have hs (g : Vec → ℝ) (hg : ContDiff ℝ ∞ g) (i : Axis) :
      jet w [i, i] g = fun x => w ^ 2 * jet 1 [i, i] g x := by
    simpa only [mul_one, List.length_cons, List.length_nil] using jet_scale hg w 1 [i, i]
  funext x
  simp only [laplace, generator_sum (F := fun i : Axis => jet 1 [i, i] f)
    (fun i _ => smooth_jet hf 1 [i, i]), Finset.sum_apply, Pi.sub_apply,
    remainder_eq_commutator hu hκ hf, hs f hf, hs _ (smooth_generator hu hκ hf),
    generator_const_mul (smooth_jet hf _ _), mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib, neg_sub_neg]

/-- 保留输入阶数 2+|m| 与真实逐阶系数。权重可取任意实数。 -/
theorem jet_diffusion_le {w B : ℝ} {S V : ℕ → ℝ} {x : Vec}
    (hu : ContDiff ℝ ∞ (u t)) (hκ : ContDiff ℝ ∞ (κ t)) (hf : ContDiff ℝ ∞ f) (m : List Axis)
    (hs : ∀ i (p : List Axis), p.length < 2 + m.length →
      |jet w p (step w i (κ t)) x| ≤ S p.length)
    (hv : ∀ i j (p : List Axis), p.length < 2 + m.length →
      |jet w p (step 1 i (fun y => u t y j)) x| ≤ V p.length)
    (hB : ∀ p : List Axis, p.length ≤ 2 + m.length → |jet w p f x| ≤ B) :
    w ^ 2 * |jet w m (laplace (generator u κ t f) - generator u κ t (laplace f)) x| ≤
      3 * loss S V 2 m.length * B := by
  let R (i : Axis) := remainder w (u t) (κ t) f [i, i]
  have hR (i : Axis) (_ : i ∈ Finset.univ) : ContDiff ℝ ∞ (R i) :=
    smooth_remainder hu hκ hf w [i, i]
  have he := congrArg (fun g => jet w m g x) (sum_second_remainder hu hκ hf w)
  have hD : ContDiff ℝ ∞ (laplace (generator u κ t f) - generator u κ t (laplace f)) :=
    (smooth_laplace (smooth_generator hu hκ hf)).sub (smooth_generator hu hκ (smooth_laplace hf))
  change jet w m (∑ i, R i) x = jet w m (fun z => -(w ^ 2) * _) x at he
  rw [jet_sum hR, Finset.sum_apply, jet_const_mul hD] at he
  have hb (i : Axis) (_ : i ∈ Finset.univ) : |jet w m (R i) x| ≤ loss S V 2 m.length * B :=
    jet_remainder_le hu hκ hf [i, i] m hs hv hB
  have h := (Finset.abs_sum_le_sum_abs (fun i => jet w m (R i) x) Finset.univ).trans
    (Finset.sum_le_sum hb)
  rw [he] at h
  simpa only [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg w), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_ofNat, mul_assoc] using h

/-- 每个坐标二阶导数的交换余项求和后，再取 m 次加权空间导数。 -/
def diffusionLoss (c : ℝ) (S V : ℕ → ℝ) (m : ℕ) : ℝ :=
  3 * loss (fun j => c * S j) V 2 m

theorem diffusionLoss_zero (c : ℝ) (S V : ℕ → ℝ) :
    diffusionLoss c S V 0 =
      3 * (c * (S 1 + 2 * S 0) + 3 * (V 1 + 2 * V 0)) := by
  simp only [diffusionLoss, loss, binomial]
  ring

theorem diffusionLoss_one (c : ℝ) (S V : ℕ → ℝ) :
    diffusionLoss c S V 1 =
      3 * (c * (S 2 + 3 * S 1 + 2 * S 0) + 3 * (V 2 + 3 * V 1 + 2 * V 0)) := by
  simp only [diffusionLoss, loss, binomial]
  ring

theorem diffusionLoss_nonneg {c : ℝ} {S V : ℕ → ℝ} (hc : 0 ≤ c)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (n : ℕ) : 0 ≤ diffusionLoss c S V n := by
  have h := loss_mono (S := fun j => c * S j) (fun j => mul_nonneg hc (hS j)) hV n
    (show 0 ≤ (2 : ℕ) by decide)
  exact mul_nonneg (by norm_num) (by simpa only [loss] using h)

variable {d c B : ℝ} {S V : ℕ → ℝ} {M : ℝ → Vec → ℝ} {x : Vec} {k : ℕ}

/-- 第三节双时间误差中的点态估计。取 m 长度为零或一时，只需输入至二或三阶。
权重 d 可以包含从物理坐标转回单位环面的周期因子。 -/
theorem MajorizedAt.jet_diffusion (h : MajorizedAt d k S V (u t) (M t) x)
    (hu : ContDiff ℝ ∞ (u t)) (hM : ContDiff ℝ ∞ (M t)) (hf : ContDiff ℝ ∞ f) (hc : 0 ≤ c)
    (m : List Axis) (hm : 2 + m.length ≤ k)
    (hB : ∀ p : List Axis, p.length ≤ 2 + m.length → |jet d p f x| ≤ B) :
    d ^ 2 * |jet d m (laplace (generator u (fun r y => c * M r y) t f) -
      generator u (fun r y => c * M r y) t (laplace f)) x| ≤
      diffusionLoss c S V m.length * M t x * B := by
  have hκ : ContDiff ℝ ∞ (fun y => c * M t y) := contDiff_const.mul hM
  rw [diffusionLoss, mul_assoc (3 : ℝ) _ (M t x), ← loss_scale]
  refine jet_diffusion_le hu hκ hf m ?_ (fun i j p hp => h.drift i j p (hp.trans_le hm)) hB
  intro i p hp
  have hs : step d i (fun y => c * M t y) = fun y => c * step d i (M t) y := by
    funext z
    rw [step, step, fderiv_const_mul (hM.differentiable (by simp) z), smul_apply, smul_eq_mul]
    ring
  rw [hs, jet_const_mul (smooth_step hM d i), abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.envelope i p (hp.trans_le hm)) hc

end CriticalNS.Damped
