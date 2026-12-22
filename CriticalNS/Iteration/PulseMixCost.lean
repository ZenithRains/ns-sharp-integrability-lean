module

public import CriticalNS.Iteration.PulseMix
public import CriticalNS.Iteration.PulseCross

/-!
混合张量的两种质量。允许独立赋予非负权重，
交叉项使用同一份分量估计，不因同时计算两种质量而重复计数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped

variable {ι : Type*} {I : Finset ι} {u v z : Slice} {w : ι → Slice} {p : ι → Torus}
    {l a c : ℝ} {F H : TensorField} {M : ι → TensorField}

def stressWeight (l a c : ℝ) (F : TensorField) :=
  a * tensorMass (boxVolume l) F + c * physicalL1 l⁻¹ (physicalDiv l⁻¹ F)

theorem stressWeight_add (hl : 0 < l) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hF : SmoothTensor F) (hH : SmoothTensor H) :
    stressWeight l a c (F+H) ≤ stressWeight l a c F + stressWeight l a c H := by
  have h₁ : Continuous (physicalDiv l⁻¹ F) := (hF.div.smul _).continuous
  have h₂ : Continuous (physicalDiv l⁻¹ H) := (hH.div.smul _).continuous
  simp only [stressWeight, physicalDiv_add hF hH, physicalL1_boxVolume (inv_pos.mpr hl), inv_inv]
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (integral_norm_add_le (continuous_tensorValue hF) (continuous_tensorValue hH) _) ha)
    (mul_le_mul_of_nonneg_left (integral_norm_add_le h₁ h₂ _) hc)

theorem integral_norm_finset_le {E : Type*} [NormedAddCommGroup E] {f : ι → Torus → E}
    (hf : ∀ i ∈ I, Continuous (f i)) (μ : Measure Torus) [IsFiniteMeasure μ] :
    (∫ x, ‖∑ i ∈ I, f i x‖ ∂μ) ≤ ∑ i ∈ I, ∫ x, ‖f i x‖ ∂μ := by
  have hi (i : ι) (hi : i ∈ I) :=
    (hf i hi).norm.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  rw [← integral_finsetSum _ hi]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ hi) (ae_of_all _ fun _ => norm_sum_le _ _)

theorem stressWeight_sum (hl : 0 < l) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hM : ∀ i ∈ I, SmoothTensor (M i)) :
    stressWeight l a c (∑ i ∈ I, M i) ≤ ∑ i ∈ I, stressWeight l a c (M i) := by
  have h₁ (i : ι) (hi : i ∈ I) : Continuous (physicalDiv l⁻¹ (M i)) :=
    ((hM i hi).div.smul _).continuous
  simp only [stressWeight, physicalDiv_finset hM, physicalL1_boxVolume (inv_pos.mpr hl),
    inv_inv, tensorMass, tensorValue_sum, Finset.sum_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (integral_norm_finset_le (fun i hi => continuous_tensorValue (hM i hi)) _) ha)
    (mul_le_mul_of_nonneg_left (integral_norm_finset_le h₁ _) hc)

theorem stressWeight_joint (hl : 0 < l) (ha : a ≤ 1) (hc : c ≤ 1) (F : TensorField) :
    stressWeight l a c F ≤ tensorMass (boxVolume l) F + physicalL1 l⁻¹ (physicalDiv l⁻¹ F) := by
  have hd : 0 ≤ physicalL1 l⁻¹ (physicalDiv l⁻¹ F) := by
    rw [physicalL1_boxVolume (inv_pos.mpr hl)]
    exact integral_nonneg fun _ => norm_nonneg _
  exact add_le_add (mul_le_of_le_one_left (tensorMass_nonneg _ _) ha)
    (mul_le_of_le_one_left hd hc)

theorem stressWeight_background {T U V W : ℝ} {f : Slice} {y : Torus}
    (hl : 0 < l) (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z) (hf : SmoothSlice f)
    (hm : tensorMass (boxVolume l) (driftStress y u f) ≤ T)
    (hd : physicalL1 l⁻¹ (physicalDiv l⁻¹ (driftStress y u f)) ≤ U)
    (hV : EntryProducts l v f V) (hW : EntryProducts l z f W) :
    stressWeight l a c (backgroundStress u v z y f) ≤ a*T + c*U + 18*V + 18*W := by
  have h₀ := smooth_driftStress hu hf y
  have h₁ := smooth_advectiveStress hv hf
  have h₂ := smooth_advectiveStress hz hf
  have h {F H : TensorField} (hf : SmoothTensor F) (hh : SmoothTensor H) :=
    stressWeight_add hl ha.1 hc.1 hf hh
  refine (h (smoothTensor_add h₀ h₁) h₂).trans (add_le_add ((h h₀ h₁).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm ha.1)
      (mul_le_mul_of_nonneg_left hd hc.1)) ?_)) ?_)
  · exact (stressWeight_joint hl ha.2 hc.2 _).trans (hV.advective hl hv hf)
  · exact (stressWeight_joint hl ha.2 hc.2 _).trans (hW.advective hl hz hf)

theorem stressWeight_cross [DecidableEq ι] {P : ι → ι → ℝ}
    (hl : 0 < l) (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → EntryProducts l (w i) (w j) (P i j)) :
    stressWeight l a c (crossStress I w) ≤
      ∑ i ∈ I, ∑ j ∈ I.erase i, 9 * P i j := by
  have h₁ (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I.erase i) :=
    smooth_outerTensor (hw i hi) (hw j (Finset.mem_of_mem_erase hj))
  rw [crossStress_eq]
  refine (stressWeight_sum hl ha.1 hc.1
    (fun i hi => smoothTensor_finset (h₁ i hi))).trans (Finset.sum_le_sum fun i hi => ?_)
  refine (stressWeight_sum hl ha.1 hc.1 (h₁ i hi)).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' := Finset.mem_of_mem_erase hj
  exact (stressWeight_joint hl ha.2 hc.2 _).trans
    ((hp i hi j hj' (Finset.ne_of_mem_erase hj)).outer hl (hw i hi) (hw j hj'))

theorem stressWeight_mix [DecidableEq ι] {T U V W : ι → ℝ} {P : ι → ι → ℝ}
    (hl : 0 < l) (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hm : ∀ i ∈ I, tensorMass (boxVolume l) (driftStress (p i) u (w i)) ≤ T i)
    (hd : ∀ i ∈ I, physicalL1 l⁻¹ (physicalDiv l⁻¹ (driftStress (p i) u (w i))) ≤ U i)
    (hV : ∀ i ∈ I, EntryProducts l v (w i) (V i))
    (hW : ∀ i ∈ I, EntryProducts l z (w i) (W i))
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → EntryProducts l (w i) (w j) (P i j)) :
    stressWeight l a c (mixStress I u v z p w) ≤
      ∑ i ∈ I, (a*T i + c*U i + 18*V i + 18*W i + ∑ j ∈ I.erase i, 9 * P i j) := by
  have hb (i : ι) (hi : i ∈ I) := smooth_backgroundStress hu hv hz (p i) (hw i hi)
  rw [Finset.sum_add_distrib]
  refine (stressWeight_add hl ha.1 hc.1 (smoothTensor_finset hb) (smooth_crossStress hw)).trans
    (add_le_add ((stressWeight_sum hl ha.1 hc.1 hb).trans (Finset.sum_le_sum fun i hi => ?_))
      (stressWeight_cross hl ha hc hw hp))
  exact stressWeight_background hl ha hc hu hv hz (hw i hi) (hm i hi) (hd i hi) (hV i hi) (hW i hi)

def mixCost (n : ℕ) (a c T U V W P : ℝ) :=
  (n:ℝ) * (a*T + c*U + 18*V + 18*W + ((n-1 : ℕ) : ℝ) * (9*P))

theorem mix_cost_uniform {T U V W P : ℝ}
    (hl : 0 < l) (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hm : ∀ i ∈ I, tensorMass (boxVolume l) (driftStress (p i) u (w i)) ≤ T)
    (hd : ∀ i ∈ I, physicalL1 l⁻¹ (physicalDiv l⁻¹ (driftStress (p i) u (w i))) ≤ U)
    (hV : ∀ i ∈ I, EntryProducts l v (w i) V)
    (hW : ∀ i ∈ I, EntryProducts l z (w i) W)
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → EntryProducts l (w i) (w j) P) :
    stressWeight l a c (mixStress I u v z p w) ≤ mixCost I.card a c T U V W P := by
  classical
  refine (stressWeight_mix (T := fun _ => T) (U := fun _ => U) (V := fun _ => V)
    (W := fun _ => W) (P := fun _ _ => P) hl ha hc hu hv hz hw hm hd hV hW hp).trans_eq ?_
  rw [mixCost, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]

theorem weighted_residual {price : ℝ → ℝ → ℝ} (hl : 0 < l) (hF : SmoothTensor F)
    (h : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      stressWeight l a c F ≤ price a c) :
    forceNorm (stressResidual l⁻¹ hF) ≤ ENNReal.ofReal (price 0 1) ∧
    stressNorm l⁻¹ (stressResidual l⁻¹ hF) ≤ ENNReal.ofReal (price 1 0) := by
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · refine (stressResidual_forceNorm _ hF).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := h 0 h₀ 1 h₁
    rw [stressWeight, zero_mul, zero_add, one_mul, physicalL1_boxVolume (inv_pos.mpr hl)] at hb
    exact hb
  · refine (stressResidual_stressNorm (inv_pos.mpr hl) hF).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [inv_inv]
    simpa only [stressWeight, zero_mul, add_zero, one_mul] using h 1 h₁ 0 h₀

end CriticalNS.Pulse
