module

public import Hexagon.BandStressMass
public import Hexagon.ResidualDyadic
public import Hexagon.RotatedMeasures
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 全部高频的可积应力，取对称无迹代表。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier
open MeasureTheory Chart Damped Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology

variable {μ : Measure Torus} {d D : ℝ} {G : Residual}

variable {T : ℕ → TensorField}

/-- 逐点取 Frobenius 空间中的级数。各分量共用同一个敛散判定。 -/
def tensorSeries (T : ℕ → TensorField) : TensorField :=
  fun i j x => (∑' n, tensorValue (T n) x) j i

theorem tensorValue_series (T : ℕ → TensorField) (x : Torus) :
    tensorValue (tensorSeries T) x = ∑' n, tensorValue (T n) x := rfl

theorem tensorSeries_L1 (hi : ∀ n, Integrable (tensorValue (T n)) μ)
    (hs : Summable fun n => tensorMass μ (T n)) :
    (∀ᵐ x ∂μ, Summable fun n => tensorValue (T n) x) ∧
      Integrable (tensorValue (tensorSeries T)) μ ∧
      tensorMass μ (tensorSeries T) ≤ ∑' n, tensorMass μ (T n) := by
  let F : ℕ → Lp StressSpace 1 μ := fun n => (hi n).toL1 _
  have hsF : Summable (fun n => ‖F n‖) := by
    simpa only [F, L1.norm_of_fun_eq_integral_norm, tensorMass] using hs
  have hx := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hsF)
  have he : ∀ᵐ x ∂μ, ∀ n, F n x = tensorValue (T n) x :=
    ae_all_iff.mpr fun n => (hi n).coeFn_toL1
  have ha : ∀ᵐ x ∂μ, HasSum (fun n => tensorValue (T n) x) ((∑' n, F n) x) := by
    filter_upwards [hx, he] with x h h'
    simpa only [h'] using h
  have heq : (⇑(∑' n, F n)) =ᵐ[μ] tensorValue (tensorSeries T) :=
    ha.mono fun _ h => h.tsum_eq.symm
  refine ⟨ha.mono fun _ h => h.summable, (L1.integrable_coeFn _).congr heq, ?_⟩
  have hb := norm_tsum_le_tsum_norm hsF
  rw [L1.norm_eq_integral_norm] at hb
  refine (integral_congr_ae (heq.fun_comp norm)).symm.le.trans ?_
  simpa only [F, L1.norm_of_fun_eq_integral_norm, tensorMass, Function.comp_apply] using hb

theorem tensorSeries_symmetric_trace
    (hs : ∀ n x i j, T n i j x = T n j i x) (ht : ∀ n x, ∑ i, T n i i x = 0)
    (x : Torus) :
    (∀ i j, tensorSeries T i j x = tensorSeries T j i x) ∧
      ∑ i, tensorSeries T i i x = 0 := by
  by_cases hx : Summable (fun n => tensorValue (T n) x)
  · have h (i j : Axis) :
        HasSum (fun n => T n i j x) (tensorSeries T i j x) := by
      let P : StressSpace →L[ℝ] Vec := PiLp.proj 2 (fun _ : Axis => Vec) j
      let Q : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Axis => ℝ) i
      exact (Q.comp P).hasSum hx.hasSum
    refine ⟨fun i j => (h i j).unique ?_, ?_⟩
    · simp_rw [fun n => hs n x i j]
      exact h j i
    · have hu := hasSum_sum (s := Finset.univ) (fun i _ => h i i)
      simp_rw [fun n => ht n x] at hu
      exact hu.unique hasSum_zero
  · simp [tensorSeries, tsum_eq_zero_of_not_summable hx]

theorem tensorSeries_action (D : ℝ) (hi : ∀ n, Integrable (tensorValue (T n)) μ)
    (hs : Summable fun n => tensorMass μ (T n)) (φ : SpatialTest) :
    HasSum (fun n => tensorAction D μ (T n) (hi n) φ)
      (tensorAction D μ (tensorSeries T) (tensorSeries_L1 hi hs).2.1 φ) := by
  have hi' (n : ℕ) := integrable_test_tensor D (hi n) φ
  have hs' : Summable (fun n => ∫ x, ‖⟪stressTest D φ x, tensorValue (T n) x⟫‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (hs.mul_left ‖stressTest D φ‖)
    rw [tensorMass, ← integral_const_mul]
    exact integral_mono (hi' n).norm ((hi n).norm.const_mul _) fun x =>
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((stressTest D φ).norm_coe_le_norm x) (norm_nonneg _))
  have he : (∫ x, ∑' n, ⟪stressTest D φ x, tensorValue (T n) x⟫ ∂μ) =
      tensorAction D μ (tensorSeries T) (tensorSeries_L1 hi hs).2.1 φ := by
    apply integral_congr_ae
    filter_upwards [(tensorSeries_L1 hi hs).1] with x hx
    exact ((innerSL ℝ (stressTest D φ x)).map_tsum hx).symm
  rw [← he]
  exact hasSum_integral_of_summable_integral_norm hi' hs'

theorem vectorMultiplier_symbol_sub {m n : (Axis → ℤ) → ℂ}
    (hm : FiniteSymbol m) (hn : FiniteSymbol n) (u : Slice) :
    vectorMultiplier (fun k => m k - n k) u = vectorMultiplier m u - vectorMultiplier n u := by
  funext x
  ext i
  let f := fun y => u y i
  have he : scalarMultiplier (fun k => m k - n k) f =
      fun y => scalarMultiplier m f y - scalarMultiplier n f y := by
    refine smooth_ext_of_mFourierCoeff ((hm.sub hn).smooth_scalar f)
      (ContDiff.sub (hm.smooth_scalar f) (hn.smooth_scalar f)) ?_
    intro k
    rw [(hm.sub hn).coeff_scalar, mFourierCoeff_real_sub (hm.smooth_scalar f) (hn.smooth_scalar f),
      hm.coeff_scalar, hn.coeff_scalar, sub_mul]
  exact congrFun he x

theorem bandTest_sub {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (he : 2*r = s) (φ : SpatialTest) :
    (finite_bandSymbol hr).testMap φ = lowTest hr φ - lowTest hs φ := by
  apply Subtype.ext
  change vectorMultiplier (bandSymbol r) φ.val = (lowTest hr φ).val - (lowTest hs φ).val
  rw [lowTest_eq, lowTest_eq, ← vectorMultiplier_symbol_sub (finite_lowSymbol hr)
    (finite_lowSymbol hs), ← he]
  rfl

/-- 第 n 项波长 d/2^(n+1)。bandStress 消去该频带的源，故表示源时反号。 -/
def highPiece (hd : 0 < d) (hD : 0 < D) (G : Residual) (n : ℕ) : TensorField :=
  -bandStress (wavelength_pos hd (n+1)) hD G

def highStress (hd : 0 < d) (hD : 0 < D) (G : Residual) : TensorField :=
  tensorSeries (highPiece hd hD G)

def highStressCost : ℝ := (bandStress_mass_force 0).choose

theorem highStressCost_pos : 0 < highStressCost := (bandStress_mass_force 0).choose_spec.1

theorem highPiece_integrable (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞) (n : ℕ) :
    Integrable (tensorValue (highPiece hd hD G n)) (boxVolume D⁻¹) := by
  have hs := continuous_tensorValue (smooth_bandStress (wavelength_pos hd (n+1)) hD hG)
  exact (hs.integrable_of_hasCompactSupport (.of_compactSpace _)).neg

theorem highPiece_mass (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞) (n : ℕ) :
    tensorMass (boxVolume D⁻¹) (highPiece hd hD G n) ≤
      highStressCost * wavelength d (n+1) * (forceNorm G).toReal := by
  have h := (bandStress_mass_force 0).choose_spec.2 (wavelength_pos hd (n+1)) hD hG [] rfl
  rw [physicalTensorPartial_nil, pow_zero, div_one] at h
  rwa [highPiece, ← neg_one_smul ℝ, tensorMass_smul, abs_neg, abs_one, one_mul]

theorem hasSum_wavelength (d : ℝ) : HasSum (fun n => wavelength d (n+1)) d := by
  have h := (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left (d/2)
  rw [show d/2 * (1 - (2:ℝ)⁻¹)⁻¹ = d by ring] at h
  convert h using 1
  funext n
  rw [wavelength, pow_succ, inv_pow]
  ring

theorem highPiece_mass_series (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞) :
    (Summable fun n => tensorMass (boxVolume D⁻¹) (highPiece hd hD G n)) ∧
      (∑' n, tensorMass (boxVolume D⁻¹) (highPiece hd hD G n)) ≤
        highStressCost * d * (forceNorm G).toReal := by
  have hm := ((hasSum_wavelength d).mul_left highStressCost).mul_right (forceNorm G).toReal
  have hp := highPiece_mass hd hD hG
  have hs := Summable.of_nonneg_of_le (fun n => tensorMass_nonneg _ _) hp hm.summable
  exact ⟨hs, (hs.tsum_le_tsum hp hm.summable).trans_eq hm.tsum_eq⟩

theorem highStress_symmetric_trace (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞) (x : Torus) :
    (∀ i j, highStress hd hD G i j x = highStress hd hD G j i x) ∧
      ∑ i, highStress hd hD G i i x = 0 := by
  refine tensorSeries_symmetric_trace (T := highPiece hd hD G) (fun n y i j => ?_) (fun n y => ?_) x
  · exact congrArg Neg.neg (bandStress_symmetric (wavelength_pos hd (n+1)) hD G y i j)
  · simp only [highPiece, Pi.neg_apply, Finset.sum_neg_distrib, bandStress_trace _ hD hG, neg_zero]

theorem highStress_integrable (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞) :
    Integrable (tensorValue (highStress hd hD G)) (boxVolume D⁻¹) :=
  (tensorSeries_L1 (highPiece_integrable hd hD hG) (highPiece_mass_series hd hD hG).1).2.1

theorem highStress_mass (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞) :
    tensorMass (boxVolume D⁻¹) (highStress hd hD G) ≤
      highStressCost * d * (forceNorm G).toReal :=
  let h := highPiece_mass_series hd hD hG
  (tensorSeries_L1 (highPiece_integrable hd hD hG) h.1).2.2.trans h.2

theorem highPiece_action (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞)
    (φ : SpatialTest) (n : ℕ) :
    tensorAction D (boxVolume D⁻¹) (highPiece hd hD G n) (highPiece_integrable hd hD hG n) φ =
      lowResidual (div_pos (wavelength_pos hd (n+1)) hD) G φ -
        lowResidual (div_pos (wavelength_pos hd n) hD) G φ := by
  have hl := wavelength_pos hd (n+1)
  have hs := smooth_bandStress hl hD hG
  have he (x : Torus) : tensorValue (highPiece hd hD G n) x =
      -tensorValue (bandStress hl hD G) x := rfl
  simp_rw [tensorAction_apply, he, inner_neg_right, integral_neg]
  rw [stressResidual_stress hD hs, stressResidual_apply]
  have hdiv (x : Torus) : D⁻¹ • tensorDiv (bandStress hl hD G) x =
      -residualBand hl hD G x := congrFun (bandStress_div hl hD hG) x
  simp_rw [hdiv, inner_neg_right,
    integral_neg, neg_neg, residualBand_action hl hD hG]
  rw [bandTest_sub (div_pos hl hD) (div_pos (wavelength_pos hd n) hD)
    (by rw [wavelength_succ]; ring), map_sub]
  rfl

theorem highResidual_bound (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞)
    (φ : SpatialTest) :
    |G φ - lowResidual (div_pos hd hD) G φ| ≤
      lowMoment * d * (forceNorm G).toReal * ‖stressTest D φ‖ := by
  have hp := mul_nonneg lowMoment_pos.le hd.le
  have hi : stressNorm D (highResidual (div_pos hd hD) G) ≤
      ENNReal.ofReal (lowMoment * d * (forceNorm G).toReal) := by
    rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal hG]
    exact highResidual_stress_physical hd hD G
  have h := dualSize_bound (J := stressTest D) (mul_nonneg hp ENNReal.toReal_nonneg) hi φ
  rwa [highResidual_eq, LinearMap.sub_apply] at h

theorem lowResidual_tendsto (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞)
    (φ : SpatialTest) :
    Tendsto (fun n => lowResidual (div_pos (wavelength_pos hd n) hD) G φ) atTop (𝓝 (G φ)) := by
  have ht : Tendsto (wavelength d) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    unfold wavelength
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using h.const_mul d
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => lowMoment * wavelength d n * (forceNorm G).toReal *
    ‖stressTest D φ‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs, abs_sub_comm]
    exact highResidual_bound (wavelength_pos hd n) hD hG φ
  · simpa only [mul_zero, zero_mul] using
      (((ht.const_mul lowMoment).mul_const (forceNorm G).toReal).mul_const ‖stressTest D φ‖)

/-- 在任意正截止尺度上，逐测试场求和即高通残差，无需 d/D 是二进数。 -/
theorem highStress_action (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞) :
    tensorAction D (boxVolume D⁻¹) (highStress hd hD G) (highStress_integrable hd hD hG) =
      highResidual (div_pos hd hD) G := by
  ext φ
  have h := (tensorSeries_action D (highPiece_integrable hd hD hG)
      (highPiece_mass_series hd hD hG).1 φ).tendsto_sum_nat
  let A (n : ℕ) := lowResidual (div_pos (wavelength_pos hd n) hD) G φ
  simp_rw [highPiece_action hd hD hG φ] at h
  change Tendsto (fun N => ∑ n ∈ Finset.range N, (A (n+1) - A n)) atTop _ at h
  simp_rw [Finset.sum_range_sub A] at h
  have h' := (lowResidual_tendsto hd hD hG φ).sub_const (A 0)
  have hz : A 0 = lowResidual (div_pos hd hD) G φ := by simp [A, wavelength]
  rw [highResidual_eq, LinearMap.sub_apply, ← hz]
  exact tendsto_nhds_unique h h'

theorem highPiece_shift (hd : 0 < d) (hD : 0 < D) (G : Residual) (k n : ℕ) :
    highPiece hd hD G (k+n) = highPiece (wavelength_pos hd k) hD G n := by
  have he : wavelength d (k+n+1) = wavelength (wavelength d k) (n+1) := by
    rw [Nat.add_assoc, wavelength, wavelength, wavelength, pow_add]
    field_simp
  unfold highPiece
  congr 2

/-- 去掉最初 k 个频带之后，求和常数保持不变，尺度减为 d/2^k。 -/
theorem highStress_tail (hd : 0 < d) (hD : 0 < D) (hG : forceNorm G ≠ ∞) (k : ℕ) :
    tensorMass (boxVolume D⁻¹)
      (highStress hd hD G - ∑ n ∈ Finset.range k, highPiece hd hD G n) ≤
      highStressCost * wavelength d k * (forceNorm G).toReal := by
  have hi := tensorSeries_L1 (highPiece_integrable hd hD hG) (highPiece_mass_series hd hD hG).1
  refine le_trans (le_of_eq ?_) (highStress_mass (wavelength_pos hd k) hD hG)
  apply integral_congr_ae
  filter_upwards [hi.1] with x hx
  apply congrArg norm
  change tensorValue (highStress hd hD G) x -
    tensorValue (∑ n ∈ Finset.range k, highPiece hd hD G n) x = _
  rw [tensorValue_sum, highStress, tensorValue_series, highStress, tensorValue_series,
    ← hx.sum_add_tsum_nat_add k, add_sub_cancel_left]
  exact tsum_congr fun n => by rw [Nat.add_comm, highPiece_shift]

end Hexagon.Fourier
