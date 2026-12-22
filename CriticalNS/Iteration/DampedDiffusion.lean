module

public import CriticalNS.Iteration.DampedAdjKernel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# 移动局域算子的扩散交换子

中心核和空间截断分别微分，得到单次与两次交换。
同一个扩散误差有两种展开，第二种把单次交换的外层导数留给测试场。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Bogovskii MeasureTheory Set Metric
open scoped ContDiff

variable {D r b : ℝ} {ρ : Vec → ℝ} {u : Slice} {χ : Torus → ℝ}

theorem partialSlice_cutoffCross (hχ : SmoothScalar χ) (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (cutoffCross χ u) =
      cutoffCross χ (partialSlice j u) + cutoffCross (partialX j χ) u := by
  have hp (i k : Axis) : SmoothScalar (fun y => u y i * partialX k χ y) :=
    ContDiff.mul (hu i) (hχ.partialX k)
  ext x i
  simp only [Pi.add_apply,PiLp.add_apply,partialSlice_apply,cutoffCross_apply,
    partialX_sub (hp _ _) (hp _ _),partialX_mul (hu _) (hχ.partialX _),
    partialX_comm hχ j]
  abel

theorem partialSlice_cutoff_mul (hχ : SmoothScalar χ) (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (fun x => χ x • u x) =
      (fun x => χ x • partialSlice j u x) + (fun x => partialX j χ x • u x) := by
  ext x i
  simp only [Pi.add_apply,PiLp.add_apply,partialSlice_apply,PiLp.smul_apply,smul_eq_mul]
  exact (partialX_mul hχ (hu i) j x).trans (add_comm _ _)

theorem AdjKernel.partial_cross (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (unitAdj ρ (cutoffCross χ u)) =
      unitAdj ρ (cutoffCross χ (partialSlice j u)) +
      unitAdj ρ (cutoffCross (partialX j χ) u) +
      unitAdj (dir (Hill.axis j) ρ) (cutoffCross χ u) := by
  rw [h.partial h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u),
    partialSlice_cutoffCross hχ hu,
    h.add h₀ hb (cutoffCross_smooth hχ (smooth_partialSlice hu j))
      (cutoffCross_smooth (hχ.partialX j) hu) (cutoffCross_outside hc _)
      (cutoffCross_outside (fun _ hx => partialX_outside hc hx j) u)]

def cutCommutator (hr : 0 < r) (χ : Torus → ℝ) (j : Axis) (u : Slice) : Slice :=
  unitLocal hr (partialX j χ) u +
  unitAdj (dir (Hill.axis j) (density hr)) (cutoffCross χ u)

def cutDouble (hr : 0 < r) (χ : Torus → ℝ) (j : Axis) (u : Slice) : Slice :=
  unitLocal hr (partialX j (partialX j χ)) u +
    (2:ℝ) • unitAdj (dir (Hill.axis j) (density hr)) (cutoffCross (partialX j χ) u) +
    unitAdj (dir (Hill.axis j) (dir (Hill.axis j) (density hr))) (cutoffCross χ u)

def diffusionInput (D : ℝ) (hr : 0 < r) (χ : Torus → ℝ) (u : Slice) : Slice :=
  physicalLaplace D (unitLocal hr χ u) - unitLocal hr χ (physicalLaplace D u)

theorem cutCommutator_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) : SmoothSlice (cutCommutator hr χ j u) :=
  (unitLocal_smooth hr h₀ hb (hχ.partialX j) (fun _ hx => partialX_outside hc hx j) hu).add
    (((AdjKernel.center hr).deriv j).output h₀ hb (cutoffCross_smooth hχ hu)
      (cutoffCross_outside hc u))

theorem cutDouble_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) : SmoothSlice (cutDouble hr χ j u) := by
  have hx x (h : b < flatDist x 0) := partialX_outside hc h j
  have hk := (AdjKernel.center hr).deriv j
  exact ((unitLocal_smooth hr h₀ hb ((hχ.partialX j).partialX j)
    (fun _ h => partialX_outside hx h j) hu).add
    ((hk.output h₀ hb (cutoffCross_smooth (hχ.partialX j) hu)
      (cutoffCross_outside hx u)).smul 2)).add
    ((hk.deriv j).output h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u))

theorem diffusionInput_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) : SmoothSlice (diffusionInput D hr χ u) :=
  (smooth_physicalLaplace (unitLocal_smooth hr h₀ hb hχ hc hu) D).sub
    (unitLocal_smooth hr h₀ hb hχ hc (smooth_physicalLaplace hu D))

theorem cutCommutator_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (j : Axis) (u : Slice)
    (x : Torus) (hx : b < flatDist x 0) : cutCommutator hr χ j u x = 0 := by
  rw [cutCommutator,Pi.add_apply,
    unitLocal_outside hr h₀ hb (fun _ h => partialX_outside hc h j) u x hx,
    ((AdjKernel.center hr).deriv j).outside h₀ hb (cutoffCross_outside hc u) x hx,zero_add]

theorem cutDouble_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (j : Axis) (u : Slice)
    (x : Torus) (hx : b < flatDist x 0) : cutDouble hr χ j u x = 0 := by
  have hp y (h : b < flatDist y 0) := partialX_outside hc h j
  have hk := (AdjKernel.center hr).deriv j
  rw [cutDouble,Pi.add_apply,Pi.add_apply,
    unitLocal_outside hr h₀ hb (fun _ h => partialX_outside hp h j) u x hx,Pi.smul_apply,
    hk.outside h₀ hb (cutoffCross_outside hp u) x hx,
    (hk.deriv j).outside h₀ hb (cutoffCross_outside hc u) x hx,smul_zero,zero_add,zero_add]

theorem diffusionInput_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (u : Slice)
    (x : Torus) (hx : b < flatDist x 0) : diffusionInput D hr χ u x = 0 := by
  have he := unitLocal_outside hr h₀ hb hc u
  rw [diffusionInput,Pi.sub_apply,unitLocal_outside hr h₀ hb hc _ x hx,sub_zero,
    physicalLaplace,Pi.smul_apply,laplacianSlice,Finset.sum_apply,
    Finset.sum_eq_zero (fun j _ => partialSlice_outside (partialSlice_outside he j) j x hx),
    smul_zero]

theorem cutCommutator_eq (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (unitLocal hr χ u) =
      unitLocal hr χ (partialSlice j u) + cutCommutator hr χ j u := by
  have he : unitLocal hr χ u = (fun x => χ x • u x) + unitCurlAdj hr (cutoffCross χ u) := rfl
  have hf : SmoothSlice (fun x => χ x • u x) := fun i => ContDiff.mul hχ (hu i)
  have hg y (h : b < flatDist y 0) := partialX_outside hc h j
  have hi := cutoffCross_outside hc u
  rw [he,partialSlice_add hf (unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hu) hi),
    partialSlice_cutoff_mul hχ hu j,unitCurlAdj_eq_adj hr h₀ hb hi,
    (AdjKernel.center hr).partial_cross h₀ hb hχ hc hu j,
    ← unitCurlAdj_eq_adj hr h₀ hb (cutoffCross_outside hc _),
    ← unitCurlAdj_eq_adj hr h₀ hb (cutoffCross_outside hg _)]
  funext x
  simp only [unitLocal,cutCommutator,Pi.add_apply]
  abel

theorem cutDouble_eq (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (cutCommutator hr χ j u) =
      cutCommutator hr χ j (partialSlice j u) + cutDouble hr χ j u := by
  have hp x (h : b < flatDist x 0) := partialX_outside hc h j
  have hk := (AdjKernel.center hr).deriv j
  rw [cutCommutator,partialSlice_add (unitLocal_smooth hr h₀ hb (hχ.partialX j) hp hu)
    (hk.output h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u)),
    cutCommutator_eq hr h₀ hb (hχ.partialX j) hp hu j,
    hk.partial_cross h₀ hb hχ hc hu j,cutDouble,two_smul]
  unfold cutCommutator
  abel

theorem diffusion_force_form (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) :
    diffusionInput D hr χ u =
      (D^2)⁻¹ • ∑ j, ((2:ℝ) • cutCommutator hr χ j (partialSlice j u) +
        cutDouble hr χ j u) := by
  have ht (j) := smooth_partialSlice (smooth_partialSlice hu j) j
  rw [diffusionInput,physicalLaplace,physicalLaplace,unitLocal_smul,
    ← smul_sub,laplacianSlice,laplacianSlice,unitLocal_sum hr h₀ hb hχ hc _
      (V := fun j => partialSlice j (partialSlice j u)) (fun j _ => ht j),
    ← Finset.sum_sub_distrib]
  refine congrArg ((D^2)⁻¹ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [cutCommutator_eq hr h₀ hb hχ hc hu j,
    partialSlice_add (unitLocal_smooth hr h₀ hb hχ hc (smooth_partialSlice hu j))
      (cutCommutator_smooth hr h₀ hb hχ hc hu j),
    cutCommutator_eq hr h₀ hb hχ hc (smooth_partialSlice hu j) j,
    cutDouble_eq hr h₀ hb hχ hc hu j,two_smul]
  abel

theorem diffusion_stress_form (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) :
    diffusionInput D hr χ u =
      (D^2)⁻¹ • ∑ j, ((2:ℝ) • partialSlice j (cutCommutator hr χ j u) -
        cutDouble hr χ j u) := by
  rw [diffusion_force_form D hr h₀ hb hχ hc hu]
  refine congrArg ((D^2)⁻¹ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [cutDouble_eq hr h₀ hb hχ hc hu j,two_smul,two_smul]
  abel

theorem diffusion_projected (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) :
    leray (diffusionInput D hr χ u) =
      physicalLaplace D (leray (unitLocal hr χ u)) -
      leray (unitLocal hr χ (physicalLaplace D u)) := by
  have hx := unitLocal_smooth hr h₀ hb hχ hc hu
  rw [diffusionInput,leray_sub (smooth_physicalLaplace hx D)
    (unitLocal_smooth hr h₀ hb hχ hc (smooth_physicalLaplace hu D)),
    physicalLaplace,physicalLaplace,physicalLaplace,
    leray_smul (smooth_laplacianSlice hx),leray_laplacianSlice hx]

end CriticalNS.Fourier
