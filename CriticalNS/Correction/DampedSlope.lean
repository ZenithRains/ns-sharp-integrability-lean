module

public import CriticalNS.Correction.DampedCorrection
import Mathlib.Tactic.Positivity

/-!
# 任意空间阶的时间导数界

热输入与解的终点一起变动。每个原子给出联合连续的时间斜率，
有限和的开关用所有原子斜率的范数和控制。此处只需固定一步的有限常数，
数量估计仍由带符号前缀的抵消给出。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter PDE.Analysis PDE.Analysis.ODE
open scoped ENNReal NNReal

variable {a b s L r₀ d ν R A : ℝ} {v Y : Velocity}

theorem HeatImpulse.solution_joint (h : HeatImpulse L d ν s R Y)
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hs : s ∈ Icc a b)
    (l : List Axis) :
    ContinuousOn (Function.uncurry fun r => partialsSlice l
      (solution L (retained L r₀) (wavelength L) v a b r s (Y r))) (Icc a b ×ˢ univ) ∧
    ContinuousOn (Function.uncurry fun r => partialsSlice l
      (solutionSlope ν L r₀ v a b r s (Y r))) (Icc a b ×ˢ univ) := by
  obtain ⟨hu,hκ,hp,hq,_,hf⟩ := dyadic_coefficients hL h₀ hv
  have he (i : Axis) :
      ContinuousOn (fun z : ℝ × Vec => partialsSlice l
        (solution L (retained L r₀) (wavelength L) v a b z.1 s (Y z.1)) (wrap z.2) i)
        (Icc a b ×ˢ univ) ∧
      ContinuousOn (fun z : ℝ × Vec => partialsSlice l
        (solutionSlope ν L r₀ v a b z.1 s (Y z.1)) (wrap z.2) i) (Icc a b ×ˢ univ) := by
    have hZ := smooth_transport_final_varying hf hu hκ hs (h.spatial hd hL i (Icc a b))
    have hD := (smooth_transport_final_varying hf hu hκ hs
      (h.spatial_laplacian hd hL i)).sub_scalar (hu.generator hκ hZ)
    have hX (r : ℝ) (hr : r ∈ Icc a b) := advect_wrap hf.isLipschitzFieldOn hp hq hs hr (Y r) i
    refine ⟨(hZ.jet 1 l 0).continuousOn.congr (fun z hz =>
      partialsSlice_lift i (hX z.1 hz.1) (hZ.slice hz.1) l z.2),?_⟩
    refine (hD.jet 1 l 0).continuousOn.congr fun z hz => ?_
    refine partialsSlice_lift i ?_ (hD.slice hz.1) l z.2
    intro y
    rw [solutionSlope,Pi.sub_apply,PiLp.sub_apply]
    exact congrArg₂ (· - ·)
      (advect_wrap hf.isLipschitzFieldOn hp hq hs hz.1 ((ν/L^2) • laplacianSlice (Y z.1)) i y)
      (generatorSlice_lift hp hq hz.1 i (hX z.1 hz.1) ((hZ.slice hz.1).differentiable (by simp)) y)
  exact ⟨continuousOn_of_wrap (hs.1.trans hs.2) (continuousOn_of_coords fun i => (he i).1),
    continuousOn_of_wrap (hs.1.trans hs.2) (continuousOn_of_coords fun i => (he i).2)⟩

section Prefix

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ}
  {Y : ι → ℝ → Slice} {R : ι → ℝ} {lo hi : ↥I → ℝ}
  {S : Finset Freq} {Z : ↥I → ℝ → Residual}

theorem prefixSlope_bound (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (l : List Axis) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc a b, ∀ x,
      ‖partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y t) x‖ ≤ C := by
  let F (j : ι) (z : ℝ × Torus) :=
    (-ω j z.1) • partialsSlice l (solutionSlope ν L r₀ v a b z.1 (s j) (Y j z.1)) z.2 +
      (-(deriv (ω j) z.1)) • partialsSlice l
        (solution L (retained L r₀) (wavelength L) v a b z.1 (s j) (Y j z.1)) z.2
  have hf : ContinuousOn (fun z => ∑ j ∈ I, ‖F j z‖) (Icc a b ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun j hj => ?_
    obtain ⟨hx,hy⟩ := (hY j hj).solution_joint hd hL h₀ hv (hs j hj) l
    have h₁ := (hw j hj).continuous.comp (continuous_fst (Y := Torus))
    have h₂ := ((hw j hj).continuous_deriv le_rfl).comp (continuous_fst (Y := Torus))
    exact ((h₁.neg.continuousOn.smul hy).add (h₂.neg.continuousOn.smul hx)).norm
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
  refine ⟨C.toNNReal,fun t ht x => ?_⟩
  rw [partialsSlice_prefixSlope hL h₀ hv ht hs (fun j hj => (hY j hj).smooth hd hL t)]
  have hh := hC (t,x) ⟨ht,mem_univ _⟩
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hh
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ I) (fun j _ _ => norm_nonneg (F j (t,x)))).trans
    (hh.trans (Real.le_coe_toNNReal _)))


def shortSlopeCost (L d A : ℝ) (k : ℕ) :=
  ((d/L)^k)⁻¹ * (bandPotentialConstant k * (A * (d^2)⁻¹))

theorem shortSlopeCost_nonneg (hL : 0 < L) (hd : 0 < d) (hA : 0 ≤ A) (k : ℕ) :
    0 ≤ shortSlopeCost L d A k := by
  have hc := bandPotentialConstant_pos k
  unfold shortSlopeCost
  positivity

theorem bandPotential_partial_bound (hd : 0 < d) (hL : 0 < L) (hA : 0 ≤ A)
    {G : Residual} (hG : forceNorm G ≤ ENNReal.ofReal A) (l : List Axis) (x : Torus) :
    ‖partialsSlice l (bandPotential hd hL G) x‖ ≤ shortSlopeCost L d A l.length := by
  have hc := bandPotentialConstant_pos l.length
  have hj := jetMass_le_top hL hd.le
    (smooth_bandPotential hd hL (hG.trans_lt ENNReal.ofReal_lt_top).ne) (by positivity)
    (bandPotential_bound l.length hd hL hA hG).2 x
  have hf := (Finset.single_le_sum (f := fun j => ‖(d/L)^j.length •
    partialsSlice j (bandPotential hd hL G) x‖) (fun _ _ => norm_nonneg _)
    (mem_words.mpr (le_refl l.length))).trans hj
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hf
  exact (le_inv_mul_iff₀ (by positivity : 0 < (d/L)^l.length)).mpr hf

theorem correctedSlope_bound (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j))
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) (l : List Axis) :
    ∃ C : ℝ≥0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
      ‖partialsSlice l (correctedSlope hd hL ν r₀ v a b s ω Y Z t) x‖ ≤ C := by
  obtain ⟨C,hC⟩ := prefixSlope_bound hd hL h₀ hv hs hY hw l
  refine ⟨(C + I.card * shortSlopeCost L d A l.length : ℝ).toNNReal,?_⟩
  have hb : ∀ᵐ t, ∀ j : ↥I, forceNorm (Z j t) ≤ ENNReal.ofReal A :=
    ae_all_iff.mpr fun j => (h j).bound
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hb] with t ht hz
  have hf (j : ↥I) := smooth_bandPotential hd hL ((hz j).trans_lt ENNReal.ofReal_lt_top).ne
  have hp := smooth_prefixSlope hL h₀ hv ht hs (fun j hj => (hY j hj).smooth hd hL t) ω ν
  intro x
  simp only [correctedSlope,bandSourceSum,
    partialsSlice_sub hp (smoothSlice_sum _ fun j _ => hf j),Pi.sub_apply,
    partialsSlice_sum hf,Finset.sum_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (hC t ht x) ?_).trans (Real.le_coe_toNNReal _))
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    bandPotential_partial_bound hd hL (h j).nonneg (hz j) l x).trans_eq (by simp))

end Prefix
end CriticalNS.Damped
