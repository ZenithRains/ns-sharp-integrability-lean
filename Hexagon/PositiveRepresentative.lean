module

public import Hexagon.PositiveLemma
public import Hexagon.SobolevApprox
import Mathlib.Tactic.Positivity

/-!
# 有限谱矩阵场的三角多项式代表

先仅假设 L¹ 和带外系数消失。三角多项式代表唯一，由原系数直接合成。
任意零测集改值的输入在几乎处处意义下使用，连续输入则得到逐点恒等式。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart UnitAddTorus
open scoped Topology Real

variable {f g : Torus → ℝ} {S : Finset Freq} {h Q : ℝ} {H : TensorField}

theorem ae_eq_of_coeff (hf : Integrable f dx) (hg : Integrable g dx)
    (he : ∀ k, coeff f k = coeff g k) : f =ᵐ[dx] g := by
  let c : Vec := WithLp.toLp 2 fun _ => 1
  let r : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hx : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ := strongLimit_low (hf.smul_const c) hr hx
  have h₂ := strongLimit_low (hg.smul_const c) hr hx
  have hu : (fun n => vectorMultiplier (lowSymbol (r n)) (fun x => f x • c)) =
      fun n => vectorMultiplier (lowSymbol (r n)) (fun x => g x • c) := by
    ext n x i
    simp only [vectorMultiplier_apply,c,PiLp.smul_apply,
      smul_eq_mul,mul_one,scalarMultiplier]
    simp_rw [show ∀ k, mFourierCoeff (fun x => (f x : ℂ)) k =
      mFourierCoeff (fun x => (g x : ℂ)) k from he]
  rw [hu] at h₁
  have ha := (MemLp.toLp_eq_toLp_iff h₁.2.1 h₂.2.1).mp
    (tendsto_nhds_unique h₁.tendsto h₂.tendsto)
  filter_upwards [ha] with x hx
  simpa [c] using congrArg (fun z : Vec => z 0) hx

theorem finite_of_spectrum (hs : ∀ k ∉ S, coeff f k = 0) : FiniteSymbol (coeff f) := by
  refine ⟨S.finite_toSet.subset ?_,mFourierCoeff_real_neg _⟩
  exact fun k hk => by_contra (fun h => hk (hs k h))

theorem band_representative (hf : Integrable f dx) (hs : ∀ k ∉ S, coeff f k = 0) :
    kernel (coeff f) ∈ band S ∧ kernel (coeff f) =ᵐ[dx] f := by
  have h₀ := finite_of_spectrum hs
  have he (k) : coeff (kernel (coeff f)) k = coeff f k := h₀.coeff_kernel k
  exact ⟨⟨h₀.smooth_kernel,fun k hk => (he k).trans (hs k hk)⟩,
    ae_eq_of_coeff ((h₀.smooth_kernel.memLp 1).integrable le_rfl) hf he⟩

theorem continuous_mem_band (hf : Continuous f) (hs : ∀ k ∉ S, coeff f k = 0) :
    f ∈ band S := by
  obtain ⟨hk,he⟩ := band_representative (hf.integrable_of_hasCompactSupport
    (.of_compactSpace _)) hs
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  rwa [Measure.eq_of_ae_eq he hk.1.continuous hf] at hk

def spectralMatrix (H : TensorField) : TensorField := fun i j => kernel (coeff (H i j))

theorem spectral_matrix (hh : 0 < h)
    (hi : ∀ i j, Integrable (H i j) dx)
    (hsp : ∀ i j k, Q < ‖scaledFrequency h k‖ → coeff (H i j) k = 0)
    (hs : ∀ᵐ x ∂dx, ∀ i j, H i j x = H j i x) :
    let G := spectralMatrix H
    (∀ i j, G i j ∈ band (freqBall h Q)) ∧
    (∀ x i j, G i j x = G j i x) ∧
    (∀ᵐ x ∂dx, ∀ i j, G i j x = H i j x) := by
  intro G
  have hr (i j) : G i j ∈ band (freqBall h Q) ∧ G i j =ᵐ[dx] H i j :=
    band_representative (hi i j) (fun k hk =>
      hsp i j k (lt_of_not_ge (fun h => hk ((mem_freqBall hh).mpr h))))
  refine ⟨fun i j => (hr i j).1,?_,ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (hr i j).2⟩
  intro x i j
  have he' : H i j =ᵐ[dx] H j i := hs.mono fun _ hx => hx i j
  have he : G i j =ᵐ[dx] G j i := (hr i j).2.trans (he'.trans (hr j i).2.symm)
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  exact congrFun (Measure.eq_of_ae_eq he (hr i j).1.1.continuous (hr j i).1.1.continuous) x

theorem spectral_congruence {G : TensorField}
    (he : ∀ᵐ x ∂dx, ∀ i j, G i j x = H i j x) {D : ℝ} (hD : 0 < D) (h : ℝ) :
    positiveAverage h G = positiveAverage h H ∧
    tensorMass (boxVolume D⁻¹) G = tensorMass (boxVolume D⁻¹) H := by
  have htv : tensorValue G =ᵐ[dx] tensorValue H := by
    filter_upwards [he] with x hx
    exact PiLp.ext fun j => PiLp.ext fun i => hx i j
  constructor
  · have hm (k : Freq) : mFourierCoeff (fun x => (‖tensorValue G x‖ : ℂ)) k =
        mFourierCoeff (fun x => (‖tensorValue H x‖ : ℂ)) k := by
      rw [mFourierCoeff_eq_integral_dx,mFourierCoeff_eq_integral_dx]
      apply integral_congr_ae
      filter_upwards [htv] with x hx
      rw [hx]
    simp only [positiveAverage,scalarMultiplier,hm]
  simp only [tensorMass,integral_boxVolume (inv_pos.mpr hD)]
  exact congrArg _ (integral_congr_ae (htv.mono fun _ hx => congrArg norm hx))

/-- 单位环面的整数频率 k 在物理边长 D 下对应 (2π/D) k。 -/
theorem spectrum_radius {d D : ℝ} (hd : 0 < d) (k : Freq) :
    Q < ‖scaledFrequency (d/D) k‖ ↔
      Q/d < ‖(2*π/D) • Rotations.frequency k‖ := by
  have he : scaledFrequency (d/D) k = d • ((2*π/D) • Rotations.frequency k) := by
    rw [scaledFrequency,smul_smul]
    congr 1
    ring
  rw [he,norm_smul,Real.norm_of_nonneg hd.le,div_lt_iff₀' hd]

theorem physical_mem_band {d D : ℝ} (hd : 0 < d) (hD : 0 < D) :
    f ∈ band (freqBall (d/D) Q) ↔ Continuous f ∧
      ∀ k, Q/d < ‖(2*π/D) • Rotations.frequency k‖ → coeff f k = 0 := by
  have hh := div_pos hd hD
  constructor
  · intro hf
    exact ⟨hf.1.continuous,fun k hk =>
      ((mem_freq_band hh).mp hf).2 k ((spectrum_radius hd k).mpr hk)⟩
  rintro ⟨hf,hs⟩
  exact continuous_mem_band hf (fun k hk => hs k ((spectrum_radius hd k).mp
    (lt_of_not_ge (fun hu => hk ((mem_freqBall hh).mpr hu)))))

end Hexagon.Positive
