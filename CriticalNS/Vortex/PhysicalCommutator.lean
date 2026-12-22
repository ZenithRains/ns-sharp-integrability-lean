module

public import CriticalNS.Vortex.PhysicalPairing
public import CriticalNS.Vortex.CommutatorNorm
import CriticalNS.Transport.HeatProjection

/-! 第三节。实际低频漂移、固定包络与物理扩散交换项。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart PDE.Analysis CriticalNS.Fourier CriticalNS.Scheme
open scoped ENNReal NNReal ContDiff

variable {L d r₀ z t U A B a b s : ℝ} {k : ℕ} {v : Velocity} {f : Slice}

theorem weightedNorm_const_smul (d : ℝ) (k : ℕ) (p : ℝ≥0∞) (g : List Axis → Slice) (c : ℝ) :
    weightedNorm d k p (fun j => c • g j) = ‖c‖ₑ * weightedNorm d k p g := by
  rw [weightedNorm, weightedNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [eLpNorm_const_smul, mul_left_comm]

theorem physical_diffusion_scale (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (hf : SmoothSlice f) :
    ENNReal.ofReal d ^ 2 * physicalNorm L d k 1
      (fun l => partialsSlice l ((L ^ 2)⁻¹ • f)) =
    ENNReal.ofReal (L ^ 3) * (ENNReal.ofReal (d / L) ^ 2 *
      weightedNorm (d / L) k 1 (fun l => partialsSlice l f)) := by
  simp_rw [physicalNorm_one hL hd, partialsSlice_smul hf]
  rw [weightedNorm_const_smul _ _ _ (fun l => partialsSlice l f), mul_left_comm,
    ← mul_assoc (ENNReal.ofReal d ^ 2), ← ofReal_norm,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg L)), ← ENNReal.ofReal_pow hd,
    ← ENNReal.ofReal_mul (sq_nonneg d), ← ENNReal.ofReal_pow (div_nonneg hd hL.le),
    div_pow, div_eq_mul_inv (d ^ 2)]

/-- 空间光滑的单一时刻切片本身就是退化闭区间上的光滑族。 -/
theorem spatiallySmooth_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec → E} (hf : ContDiff ℝ ∞ (F t)) : SpatiallySmooth F (Icc t t) := by
  intro n
  refine (isSmoothFamilyOn_const (contDiff_infty.mp hf n)).congr fun r hr => ?_
  rw [le_antisymm hr.2 hr.1]

theorem smooth_coarseDrift_at {ι : Type} {ρ : ι → ℝ} {J : Finset ι}
    (hL : 0 < L) (hρ : ∀ j ∈ J, 0 < ρ j) (v : Velocity) (t : ℝ) :
    ContDiff ℝ ∞ (coarseDrift L J ρ v t) := by
  have h : coarseDrift L J ρ v t = (fun x => ∑ j ∈ J, drift L (velocityBand L (ρ j) v) t x) := by
    funext x
    simp only [coarseDrift, bandDrift, Finset.sum_apply]
  rw [h]
  refine ContDiff.sum fun j hj => ?_
  have hv := (finite_bandSymbol (div_pos (hρ j hj) hL)).smooth_vector (v t)
  exact (ContDiff.comp (g := fun y => velocityBand L (ρ j) v t (project y)) hv.contDiff
    (PiLp.contDiff_ofLp (p := 2))).const_smul _

/-- 使用物理拉普拉斯 L⁻²Δ 和实际的固定阻尼系数。 -/
def physicalCommutator (L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) : Slice :=
  (L ^ 2)⁻¹ • diffusionCommutator
    (coarseDrift L (retained L r₀) (wavelength L) v)
    (fun r y => fixedDamping * totalEnvelope positiveKernel L (retained L r₀)
      (wavelength L) v r y) t f

def commutatorCost (k : ℕ) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal (diffusionLoss fixedDamping (envelopeCosts 36 4)
    (velocityCosts 36 lowerMass) l.length)

theorem commutatorCost_ne_top (k : ℕ) : commutatorCost k ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top

/-- 固定时刻的物理交换界不需要时间正则性、散度或旧速度范数。 -/
theorem physicalCommutator_bound (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀)
    (hf : SmoothSlice f) (v : Velocity) (t : ℝ) (k : ℕ) :
    SmoothSlice (physicalCommutator L r₀ v t f) ∧
    ENNReal.ofReal d ^ 2 * physicalNorm L d k 1
      (fun j => partialsSlice j (physicalCommutator L r₀ v t f)) ≤
    commutatorCost k * physicalNorm L d (2 + k) 1
      (fun j y => majorant L r₀ v t y • partialsSlice j f y) := by
  let J := retained L r₀
  let u := coarseDrift L J (wavelength L) v
  let M := totalEnvelope positiveKernel L J (wavelength L) v
  have hρ (j : ℕ) (hj : j ∈ J) : d ≤ wavelength L j :=
    h₀.trans ((mem_retained (hd.trans_le h₀)).mp hj)
  have hu : SpatiallySmooth u (Icc t t) :=
    spatiallySmooth_at (smooth_coarseDrift_at hL (fun j hj => hd.trans_le (hρ j hj)) v t)
  have hM : SpatiallySmooth M (Icc t t) := by
    refine spatiallySmooth_at ?_
    have hm := smooth_wrap (majorant_smooth hL r₀ v t)
    exact (show (majorant L r₀ v t ∘ wrap) = M t from funext (majorant_wrap L r₀ v t)) ▸ hm
  have hp : PeriodicOn u (Icc t t) := by
    unfold u coarseDrift
    rw [bandDrift_eq]
    exact periodic_drift _ _ _
  have hq : PeriodicOn M (Icc t t) := periodic_bandEnvelope _ _ _
  have ht : t ∈ Icc t t := ⟨le_rfl, le_rfl⟩
  have hc : 0 ≤ fixedDamping := zero_le_one.trans (dampingCoeff_ge _ _ _)
  have hmaj := actual_kernel.majorized hL hd hρ v (2 + k) t
  have hb := diffusion_weighted_bound hu hM hp hq ht hf (div_pos hd hL).le hc
    (envelopeCosts_nonneg 36 4) (velocityCosts_nonneg 36 lowerMass_pos.le)
    hmaj (n := k) le_rfl (p := 1) le_rfl
  have hrep (y : Torus) : M t (rep y) = majorant L r₀ v t y := by
    exact (majorant_wrap L r₀ v t (rep y)).symm.trans (congrArg _ (wrap_rep y))
  simp_rw [hrep] at hb
  have hD := smooth_diffusionCommutator hu (hM.scaled fixedDamping) hp
    (hq.scaled fixedDamping) ht hf
  refine ⟨hD.smul _, ?_⟩
  rw [physicalCommutator, physical_diffusion_scale hL hd.le k hD,
    physicalNorm_one hL hd.le, mul_left_comm (commutatorCost k)]
  exact mul_le_mul_right hb _


/-- 全部有序导数共用同一个可优化分割参数 z，零端点也成立。 -/
theorem physicalCommutator_interpolation (hz : 0 < z) (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hf : SmoothSlice f) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d (2 + k) ⊤ (fun j => partialsSlice j f) ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d (2 + k) 1 (fun j => partialsSlice j f) ≤ ENNReal.ofReal A) :
    ENNReal.ofReal d ^ 2 * physicalNorm L d k 1
      (fun j => partialsSlice j (physicalCommutator L r₀ v t f)) ≤
    commutatorCost k * ENNReal.ofReal
      ((midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ))) :=
  (physicalCommutator_bound hL hd h₀ hf v t k).2.trans <| mul_le_mul_right
    (physicalNorm_interpolation hz hL hd.le (hd.trans_le h₀) hv hΔ
      (g := fun j => partialsSlice j f) (fun j _ => (smooth_partialsSlice hf j).integrable)
      hU hA htop hone) _

/-- 光滑初值以实际偏导代替存在量词中的弱导数代表。 -/
theorem solution_smooth_bound {ι : Type} {J : Finset ι} {ρ : ι → ℝ}
    (hL : 0 < L) (hd : 0 < d) (hρ : ∀ j ∈ J, d ≤ ρ j)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hk : k ≤ 6) {q : ℝ≥0∞} (hq : 1 ≤ q) (hf : SmoothSlice f) :
    SmoothSlice (solution L J ρ v a b t s f) ∧
    physicalNorm L d k q (fun l => partialsSlice l (solution L J ρ v a b t s f)) ≤
      normCost k * physicalNorm L d k q (fun l => partialsSlice l f) := by
  obtain ⟨hu, hm, hpu, hpm, _, hfield, htr⟩ :=
    actual_kernel.regular (J := J) (ρ := ρ) hL (fun j hj => hd.trans_le (hρ j hj)) hv hvsm hdiv
  have hc : 1 ≤ fixedDamping := dampingCoeff_ge 36 lowerMass 4
  have hc' : 0 < fixedDamping := zero_lt_one.trans_le hc
  refine ⟨smooth_advect hfield hu (hm.scaled fixedDamping) hpu (hpm.scaled fixedDamping)
      hs ht hf, ?_⟩
  have hcost := fixedDamping_reserve hk
  have hb := advect_bound hfield hu hm hpu hpm htr hs ht hst hf (div_pos hd hL).le
    hc'.le (inv_pos.mpr hc') (inv_le_one_of_one_le₀ hc)
    (envelopeCosts_nonneg 36 4) (velocityCosts_nonneg 36 lowerMass_pos.le)
    (k := k) (by linarith) (fun r _ => actual_kernel.majorized hL hd hρ v k r) hq
  rw [physicalNorm_eq hL hd.le, physicalNorm_eq hL hd.le, mul_left_comm (normCost k)]
  rw [factor_eq, inv_inv] at hb
  exact mul_le_mul_right hb _

/-- 以中间时间 s 处的配对为输入，经过 U(t,s) 后仍保留相同插值幂次。 -/
theorem solution_commutator_bound (hz : 0 < z) (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hk : k ≤ 6)
    (hΔ : L * (∫ x, ‖laplacianSlice (v s) x‖ ∂dx) ≤ Real.sqrt B)
    (hf : SmoothSlice f) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d (2 + k) ⊤ (fun j => partialsSlice j f) ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d (2 + k) 1 (fun j => partialsSlice j f) ≤ ENNReal.ofReal A) :
    ENNReal.ofReal d ^ 2 * physicalNorm L d k 1
      (fun j => partialsSlice j (solution L (retained L r₀) (wavelength L) v a b t s
        (physicalCommutator L r₀ v s f))) ≤
    normCost k * (commutatorCost k * ENNReal.ofReal
      ((midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)))) := by
  have hρ (j : ℕ) (hj : j ∈ retained L r₀) : d ≤ wavelength L j :=
    h₀.trans ((mem_retained (hd.trans_le h₀)).mp hj)
  have he := (solution_smooth_bound hL hd hρ hv hvsm hdiv hs ht hst hk (le_refl (1 : ℝ≥0∞))
    (physicalCommutator_bound hL hd h₀ hf v s k).1).2
  refine (mul_le_mul_right he (ENNReal.ofReal d ^ 2)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right
    (physicalCommutator_interpolation hz hL hd h₀ (hvsm s hs) hΔ hf hU hA htop hone) _

end CriticalNS.Damped
