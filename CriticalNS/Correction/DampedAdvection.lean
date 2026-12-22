module

public import CriticalNS.Correction.DampedOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# 物理输运扩散算子

在单位坐标上显式保留一阶和二阶所需的 L⁻¹、L⁻²。
短项只使用粗漂移的值及首阶导数，损失 d⁻¹ 与 d⁻² 分开计算。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped ENNReal Real

variable {L d B C ν r₀ t : ℝ} {f g u : Slice} {v : Velocity} {m : Torus → ℝ}

def physicalAdvection (L : ℝ) (u f : Slice) : Slice :=
  ∑ j : Axis, (fun x => u x j) • physicalDiff L j f

def transportPart (L ν : ℝ) (u f : Slice) : Slice :=
  physicalAdvection L u f - ν • physicalLaplace L f

theorem smooth_physicalAdvection (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ) :
    SmoothSlice (physicalAdvection L u f) :=
  smoothSlice_sum _ fun j _ => smooth_scalar_product (hu j) (smooth_physicalDiff hf L j)

theorem smooth_transportPart (hu : SmoothSlice u) (hf : SmoothSlice f) (L ν : ℝ) :
    SmoothSlice (transportPart L ν u f) :=
  (smooth_physicalAdvection hu hf L).sub ((smooth_physicalLaplace hf L).smul _)

theorem physicalAdvection_apply (L : ℝ) (u f : Slice) (x : Torus) :
    physicalAdvection L u f x = ∑ j, u x j • physicalDiff L j f x := by
  rw [physicalAdvection, Finset.sum_apply]
  rfl

theorem physicalAdvection_coord (L : ℝ) (u f : Slice) (x : Torus) (i : Axis) :
    physicalAdvection L u f x i =
      ∑ j, u x j * (L⁻¹ * partialX j (fun z => f z i) x) := by
  rw [physicalAdvection_apply]
  exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
    (fun j => u x j • physicalDiff L j f x) Finset.univ

theorem physicalAdvection_add (hf : SmoothSlice f) (hg : SmoothSlice g) (L : ℝ) (u : Slice) :
    physicalAdvection L u (f+g) = physicalAdvection L u f + physicalAdvection L u g := by
  simp only [physicalAdvection,physicalDiff,partialSlice_add hf hg,smul_add,Finset.sum_add_distrib]

theorem add_physicalAdvection (L : ℝ) (u f g : Slice) :
    physicalAdvection L (f+g) u = physicalAdvection L f u + physicalAdvection L g u := by
  funext x
  simp only [Pi.add_apply,physicalAdvection_apply,PiLp.add_apply,add_smul,Finset.sum_add_distrib]

theorem transportPart_add (hf : SmoothSlice f) (hg : SmoothSlice g) (L ν : ℝ) (u : Slice) :
    transportPart L ν u (f+g) = transportPart L ν u f + transportPart L ν u g := by
  rw [transportPart,physicalAdvection_add hf hg,physicalLaplace_add hf hg,
    smul_add,transportPart,transportPart]
  abel

theorem physicalGenerator_eq (L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) :
    physicalGenerator L r₀ v t f =
      physicalAdvection L (coarseVelocity L r₀ (v t)) f + dampingTerm L r₀ v t f := by
  ext x i
  rw [Pi.add_apply,PiLp.add_apply,physicalAdvection_coord,physicalGenerator,generatorSlice_apply]
  simp only [coarseDrift_apply,PiLp.smul_apply,smul_eq_mul,← majorant_wrap,wrap_rep]
  change _ = _ + fixedDamping * (majorant L r₀ v t x * f x i)
  rw [mul_assoc]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem transportDiffusion_eq (ν L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) :
    transportDiffusion ν L r₀ v t f =
      transportPart L ν (coarseVelocity L r₀ (v t)) f + dampingTerm L r₀ v t f := by
  rw [transportDiffusion,physicalGenerator_eq,transportPart,physicalLaplace,
    smul_smul,div_eq_mul_inv]
  abel

theorem sliceNorm_product_abs (hL : 0 < L) (hd : 0 ≤ d) (hm : SmoothScalar m)
    (hf : SmoothSlice f) (hC : 0 ≤ C)
    (hb : ∀ x, |m x| + ∑ i, |d/L * partialX i m x| ≤ C) :
    sliceNorm L d 1 1 (m • f) ≤ ENNReal.ofReal C * sliceNorm L d 1 1 f := by
  have hmf := smooth_scalar_product hm hf
  have hi (j : List Axis) (_ : j ∈ words 1) := (smooth_partialsSlice hmf j).integrable
  have hj (j : List Axis) (_ : j ∈ words 1) := (smooth_partialsSlice hf j).integrable
  rw [sliceNorm,sliceNorm,physicalNorm_one_jetMass hL hd hi,physicalNorm_one_jetMass hL hd hj,
    ← ENNReal.ofReal_mul hC,mul_left_comm C,← integral_const_mul C]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left
    (integral_mono (jetMass_integrable _ hi) ((jetMass_integrable _ hj).const_mul _)
      (fun x => ?_)) (pow_pos hL _).le
  refine (jetMass_product hm hf _ x).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb x) (jetMass_nonneg _ _ _ _))
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (jetMass_one_le _ _ _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem advection_scalar_bound (hd : 0 ≤ d)
    (hu : ∀ x, ‖u x‖ + d * (∑ i, ‖physicalDiff L i u x‖) ≤ C) (j : Axis) (x : Torus) :
    |u x j| + ∑ i, |d/L * partialX i (fun y => u y j) x| ≤ C := by
  refine le_trans ?_ (hu x)
  rw [Finset.mul_sum,← Real.norm_eq_abs]
  refine add_le_add (PiLp.norm_apply_le _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [div_eq_mul_inv,mul_assoc,abs_mul,abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
    (PiLp.norm_apply_le (physicalDiff L i u x) j)) hd

theorem sliceNorm_advection (hL : 0 < L) (hd : 0 < d) (hu : SmoothSlice u)
    (hf : SmoothSlice f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖u x‖ + d * (∑ i, ‖physicalDiff L i u x‖) ≤ C) :
    sliceNorm L d 1 1 (physicalAdvection L u f) ≤ ENNReal.ofReal (C*d⁻¹) *
      sliceNorm L d 2 1 f := by
  rw [ENNReal.ofReal_mul hC,mul_assoc]
  refine (sliceNorm_sum_le L d 1 le_rfl
    (fun j _ => smooth_scalar_product (hu j) (smooth_physicalDiff hf L j))).trans ?_
  refine (Finset.sum_le_sum fun j _ => sliceNorm_product_abs hL hd.le (hu j)
    (smooth_physicalDiff hf L j) hC (advection_scalar_bound hd.le hb j)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (sliceNorm_gradient hf hd L 1 1) _


theorem sliceNorm_transportPart (hL : 0 < L) (hd : 0 < d) (hu : SmoothSlice u)
    (hf : SmoothSlice f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖u x‖ + d * (∑ i, ‖physicalDiff L i u x‖) ≤ C) (ν : ℝ) :
    sliceNorm L d 1 1 (transportPart L ν u f) ≤ ENNReal.ofReal
      (C*d⁻¹ + |ν| * (d^2)⁻¹) * sliceNorm L d 3 1 f := by
  rw [transportPart,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (abs_nonneg ν),add_mul,mul_assoc (ENNReal.ofReal |ν|)]
  refine (sliceNorm_sub_le L d 1 le_rfl (smooth_physicalAdvection hu hf L)
    ((smooth_physicalLaplace hf L).smul ν)).trans (add_le_add ?_ ?_)
  · exact (sliceNorm_advection hL hd hu hf hC hb).trans
      (mul_le_mul_right (sliceNorm_mono L le_rfl (by decide : 2 ≤ 3) _ _) _)
  rw [sliceNorm_smul _ _ _ _ (smooth_physicalLaplace hf L)]
  exact mul_le_mul_right (sliceNorm_laplace hf hd L 1 le_rfl) _

def coarseCost (B d r₀ : ℝ) :=
  8 * (3/π)^3 * √B / r₀ * (1+d/r₀)

theorem coarseCost_nonneg (hd : 0 ≤ d) (h₀ : 0 < r₀) (B : ℝ) :
    0 ≤ coarseCost B d r₀ := by unfold coarseCost; positivity

theorem coarseCost_bound (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀)
    (hu : SmoothSlice u) (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) (x : Torus) :
    ‖coarseVelocity L r₀ u x‖ + d * (∑ i, ‖physicalDiff L i (coarseVelocity L r₀ u) x‖)
      ≤ coarseCost B d r₀ := by
  have hv := coarse_LInf hL h₀ hu hΔ [] x
  have hg := Finset.sum_le_sum (s := Finset.univ) fun j _ => coarse_LInf hL h₀ hu hΔ [j] x
  simp only [physicalPartial_singleton,physicalPartial_nil] at hv hg
  refine (add_le_add hv (mul_le_mul_of_nonneg_left hg hd)).trans_eq ?_
  simp only [List.length_cons,List.length_nil,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,coarseCost]
  norm_num
  field_simp
  ring

theorem short_transport_exact {C : ℝ} (hL : 0 < L) (hd : 0 < d) (h₀ : 0 < r₀)
    (hB : 0 < B) (hu : SmoothSlice u) (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B)
    (hf : SmoothSlice f) (h : sliceNorm L d 3 1 f ≤ ENNReal.ofReal (C * Scale.τ B * d)) :
    sliceNorm L d 1 1 (transportPart L (√B)⁻¹ (coarseVelocity L r₀ u) f) ≤
      ENNReal.ofReal (C * (coarseCost B d r₀ + (√B)⁻¹*d⁻¹) * Scale.τ B) := by
  have hc := coarseCost_nonneg hd.le h₀ B
  refine (sliceNorm_transportPart hL hd (smooth_coarse hL r₀ u) hf hc
    (coarseCost_bound hL hd.le h₀ hu hΔ) _).trans ((mul_le_mul_right h _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity),abs_of_nonneg (by positivity : 0 ≤ (√B)⁻¹)]
  congr 1
  field_simp

theorem short_transport_scale (hB : 0 < B) (hd : 0 < d) (C : ℝ) :
    C * (coarseCost B d (coarseRadius B d) + (√B)⁻¹*d⁻¹) * Scale.τ B =
      C * (8 * (3 / π) ^ 3 * (1 + B ^ (-(1 - Scale.α))) * B ^ (-(2 - Scale.α)) + (B ^ 2)⁻¹) * d⁻¹ := by
  have hb := Real.rpow_pos_of_pos hB (1 - Scale.α)
  have hs := Real.sqrt_pos.mpr hB
  have he : B ^ (-(2 - Scale.α)) = (B * B ^ (1 - Scale.α))⁻¹ := by
    rw [Real.rpow_neg hB.le, show (2 - Scale.α : ℝ) = 1 + (1 - Scale.α) by ring, Real.rpow_add hB,
      Real.rpow_one]
  rw [coarseCost, coarseRadius, Scale.τ, he, Real.rpow_neg hB.le]
  field_simp
  rw [Real.sq_sqrt hB.le]
  ring

end CriticalNS.Damped
