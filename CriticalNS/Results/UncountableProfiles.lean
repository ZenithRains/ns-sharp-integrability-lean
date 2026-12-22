module

public import CriticalNS.Results.Existence
public import CriticalNS.Foundation.FiniteMultiplier
public import Mathlib.Analysis.Real.Cardinality

/-! 非零解的平移轨道。固定正能量时刻，比较环面 L² 等价类，避免把零测集上的修改计为新解。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter CriticalNS.Fourier UnitAddTorus
open scoped Topology ENNReal ContDiff

variable {f g : Slice} {E : ℝ → ℝ} {u : Velocity} {t : ℝ} {k : Axis → ℤ}

theorem Fourier.sliceCoeff_ae (h : f =ᵐ[dx] g) (k : Axis → ℤ) :
    sliceCoeff f k = sliceCoeff g k := by
  funext i
  rw [sliceCoeff,sliceCoeff,mFourierCoeff_eq_integral_dx,mFourierCoeff_eq_integral_dx]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem Fourier.nonzero_mode (hf : MemLp f 2 dx) (hm : (∫ x, f x ∂dx) = 0)
    (he : 0 < ∫ x, ‖f x‖^2 ∂dx) :
    ∃ k : Axis → ℤ, k ≠ 0 ∧ ∃ i : Axis, sliceCoeff f k i ≠ 0 := by
  by_contra! h
  have hz (i : Axis) : sliceCoeff f 0 i = 0 := by
    let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi : (∫ x, f x i ∂dx) = 0 := by
      change (∫ x, P (f x) ∂dx) = 0
      rw [P.integral_comp_comm (hf.integrable (by norm_num)),hm,map_zero]
    rw [sliceCoeff,mFourierCoeff_zero_frequency,hi,Complex.ofReal_zero]
  have hs : modeEnergy f = 0 := by
    funext k
    have hk (i : Axis) : sliceCoeff f k i = 0 := by
      by_cases h₀ : k = 0
      · exact h₀ ▸ hz i
      exact h k h₀ i
    simp [modeEnergy,hk]
  have hn := hasSum_modeEnergy hf
  rw [hs] at hn
  exact he.ne' (hn.unique hasSum_zero)

theorem Fourier.exists_phase_ne_one (hk : k ≠ 0) : ∃ a : Torus, mFourier k a ≠ 1 := by
  by_contra! h
  have he : mFourier k = mFourier 0 := by
    rw [mFourier_zero]
    exact ContinuousMap.ext h
  have hi := mFourierCoeff_mFourier k k
  rw [he,mFourierCoeff_mFourier] at hi
  simp [hk] at hi

def translatedL2 (f : Slice) (hf : MemLp f 2 dx) (a : Torus) : Lp Vec 2 dx :=
  (hf.comp_measurePreserving (dx_translate a)).toLp (fun x => f (x+a))

theorem translatedL2_ae (hf : MemLp f 2 dx) (a : Torus) :
    ⇑(translatedL2 f hf a) =ᵐ[dx] fun x => f (x+a) :=
  (hf.comp_measurePreserving (dx_translate a)).coeFn_toLp

theorem sliceCoeff_translatedL2 (hf : MemLp f 2 dx) (a : Torus) (k : Axis → ℤ) (i : Axis) :
    sliceCoeff (translatedL2 f hf a) k i = mFourier k a * sliceCoeff f k i := by
  rw [sliceCoeff_ae (translatedL2_ae hf a)]
  exact mFourierCoeff_translate (fun x => (f x i : ℂ)) a k

theorem continuum_le_translation_orbit (hf : MemLp f 2 dx) (hm : (∫ x, f x ∂dx) = 0)
    (he : 0 < ∫ x, ‖f x‖^2 ∂dx) :
    Cardinal.continuum ≤ Cardinal.mk (range (translatedL2 f hf)) := by
  obtain ⟨k,hk,i,hi⟩ := nonzero_mode hf hm he
  obtain ⟨a,ha⟩ := exists_phase_ne_one hk
  let z := sliceCoeff f k i
  let g : Torus → ℝ := fun a => ‖mFourier k a * z - z‖
  have hg : Continuous g := (((mFourier k).continuous.mul continuous_const).sub continuous_const).norm
  have h₀ : g 0 = 0 := by
    have hp : mFourier k 0 = 1 := by simp [mFourier,fourier_apply]
    simp [g,hp]
  have h₁ : g 0 < g a := by
    rw [h₀]
    exact norm_sub_pos_iff.mpr (fun h => ha (mul_right_cancel₀ hi (h.trans (one_mul _).symm)))
  let F : Lp Vec 2 dx → ℝ := fun v => ‖sliceCoeff v k i - z‖
  have hI : Icc (g 0) (g a) ⊆ F '' range (translatedL2 f hf) := by
    refine (intermediate_value_univ 0 a hg).trans ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨_,mem_range_self x,by simp only [F,g,z,sliceCoeff_translatedL2]⟩
  rw [← Cardinal.mk_Icc_real h₁]
  exact (Cardinal.mk_le_mk_of_subset hI).trans Cardinal.mk_image_le

/-- 只计指定时刻空间切片的 L² 等价类。 -/
def profileSlices (E : ℝ → ℝ) (t : ℝ) : Set (Lp Vec 2 dx) :=
  {f | ∃ u : Velocity, Profile E u ∧ ⇑f =ᵐ[dx] u t}

theorem Profile.continuum_slices (h : Profile E u) (ht : 0 < E t) :
    Cardinal.continuum ≤ Cardinal.mk (profileSlices E t) := by
  have he : 0 < energy u t := (h.2.2.1 t).symm ▸ ht
  refine (continuum_le_translation_orbit (h.memLp_two t) (h.2.1 t) he).trans
    (Cardinal.mk_le_mk_of_subset ?_)
  rintro _ ⟨a,rfl⟩
  exact ⟨_,h.translate a,translatedL2_ae (h.memLp_two t) a⟩

theorem Profile.uncountable_slices (h : Profile E u) (ht : 0 < E t) :
    Uncountable ↥(profileSlices E t) := by
  rw [← not_countable_iff,countable_coe_iff,← Cardinal.le_aleph0_iff_set_countable]
  exact (Cardinal.aleph0_lt_continuum.trans_le (h.continuum_slices ht)).not_ge

theorem theorem11_uncountable (he : ∀ s, 0 ≤ E s)
    (hs : ContDiff ℝ ∞ E) (hc : HasCompactSupport E) (hne : E ≠ 0) :
    ∃ t : ℝ, 0 < E t ∧ Uncountable ↥(profileSlices E t) := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
  have hp : 0 < E t := (he _).lt_of_ne ht.symm
  obtain ⟨_,hu⟩ := theorem11 E he hs hc
  exact ⟨t,hp,hu.uncountable_slices hp⟩

theorem uncountable_slices_of_positive (he : LipEnergy E) (ht : 0 < E t) :
    Uncountable ↥(profileSlices E t) := by
  obtain ⟨b,hb,_,hs⟩ := small_coefficient (1+supEnergy E) 1 zero_lt_one
  obtain ⟨_,hu,_⟩ := theorem12 E he 0 b hb hs
  exact hu.uncountable_slices ht

end CriticalNS
