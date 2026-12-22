module

public import CriticalNS.Transport.ResidualNorms
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic.Linarith

/-!
连续向量场的线性泛函由等质量正测度控制。加一个连续标量变量，
在向量子空间上用次线性上界 ‖L‖ sup (a + ‖v‖) 延拓。
把 a 取为负范数直接给出支配不等式，无需坐标分解。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E]

def upperGraph (z : C(Torus, ℝ) × C(Torus, E)) : ℝ :=
  ⨆ x : Torus, z.1 x + ‖z.2 x‖

theorem le_upperGraph (z : C(Torus, ℝ) × C(Torus, E)) (x : Torus) :
    z.1 x + ‖z.2 x‖ ≤ upperGraph z :=
  le_ciSup (isCompact_range (z.1.continuous.add z.2.continuous.norm)).bddAbove x

theorem upperGraph_add (z w : C(Torus, ℝ) × C(Torus, E)) :
    upperGraph (z+w) ≤ upperGraph z + upperGraph w := by
  refine ciSup_le fun x => ?_
  change z.1 x + w.1 x + ‖z.2 x + w.2 x‖ ≤ _
  linarith [le_upperGraph z x, le_upperGraph w x, norm_add_le (z.2 x) (w.2 x)]

variable [NormedSpace ℝ E]

theorem upperGraph_smul (z : C(Torus, ℝ) × C(Torus, E)) {c : ℝ} (hc : 0 < c) :
    upperGraph (c • z) = c * upperGraph z := by
  rw [upperGraph, upperGraph, Real.mul_iSup_of_nonneg hc.le]
  refine iSup_congr fun x => ?_
  change c * z.1 x + ‖c • z.2 x‖ = _
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_add]

theorem exists_scalar_dominator (L : C(Torus, E) →L[ℝ] ℝ) :
    ∃ A : C(Torus, ℝ) →ₗ[ℝ] ℝ, Monotone A ∧ A 1 = ‖L‖ ∧
      ∀ v : C(Torus, E), |L v| ≤ A ⟨fun x => ‖v x‖, v.continuous.norm⟩ := by
  let S := LinearMap.ker (LinearMap.fst ℝ C(Torus, ℝ) C(Torus, E))
  let F : (C(Torus, ℝ) × C(Torus, E)) →ₗ.[ℝ] ℝ :=
    ⟨S, (L.toLinearMap.comp (LinearMap.snd ℝ _ _)).comp S.subtype⟩
  let N (z : C(Torus, ℝ) × C(Torus, E)) := ‖L‖ * upperGraph z
  have hhom (a : ℝ) (ha : 0 < a) (z) : N (a • z) = a * N z := by
    unfold N
    rw [upperGraph_smul _ ha, mul_left_comm]
  have hadd (z w) : N (z+w) ≤ N z + N w := by
    unfold N
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (upperGraph_add z w) (norm_nonneg L)
  have hdom (z : F.domain) : F z ≤ N z.val := by
    have hz : z.val.1 = 0 := z.property
    have hv : ‖z.val.2‖ ≤ upperGraph z.val := by
      rw [ContinuousMap.norm_le_of_nonempty]
      intro x
      simpa only [hz, ContinuousMap.zero_apply, zero_add] using le_upperGraph z.val x
    change L z.val.2 ≤ ‖L‖ * upperGraph z.val
    exact (le_abs_self _).trans ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg L)))
  obtain ⟨g, hg, hN⟩ := exists_extension_of_le_sublinear F N hhom hadd hdom
  let A := g.comp (LinearMap.inl ℝ C(Torus, ℝ) C(Torus, E))
  have hsum (f : C(Torus, ℝ)) (v : C(Torus, E)) : g (f,v) = A f + L v := by
    have hv : g (0,v) = L v := hg ⟨(0,v), rfl⟩
    rw [show (f,v) = (f,0) + (0,v) by simp, map_add, hv]
    rfl
  have hupper (f : C(Torus, ℝ)) (v : C(Torus, E)) (a : ℝ)
      (h : ∀ x, f x + ‖v x‖ ≤ a) : A f + L v ≤ ‖L‖ * a := by
    rw [← hsum]
    exact (hN _).trans (mul_le_mul_of_nonneg_left (ciSup_le h) (norm_nonneg L))
  have hpos (f : C(Torus, ℝ)) (hf : 0 ≤ f) : 0 ≤ A f := by
    have h := hupper (-f) 0 0 fun x => by
      simp only [ContinuousMap.neg_apply, ContinuousMap.zero_apply, norm_zero, add_zero, neg_nonpos]
      exact hf x
    simpa using h
  refine ⟨A, fun f g h => sub_nonneg.mp (by rw [← map_sub]; exact hpos _ (sub_nonneg.mpr h)),
    ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · simpa using hupper 1 0 1 (by simp)
    · have h := hupper (-1) 0 (-1) (by simp)
      simpa using h
  · intro v
    let f : C(Torus, ℝ) := ⟨fun x => ‖v x‖, v.continuous.norm⟩
    have h₁ := hupper (-f) v 0 (fun x => (neg_add_cancel ‖v x‖).le)
    have h₂ := hupper (-f) (-v) 0 (fun x => by
      change -‖v x‖ + ‖-v x‖ ≤ 0
      rw [norm_neg, neg_add_cancel])
    simp only [map_neg, mul_zero] at h₁ h₂
    change |L v| ≤ A f
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem exists_dominating_measure (L : C(Torus, E) →L[ℝ] ℝ) :
    ∃ μ : Measure Torus, IsFiniteMeasure μ ∧ μ.real univ = ‖L‖ ∧
      ∀ v : C(Torus, E), |L v| ≤ ∫ x, ‖v x‖ ∂μ := by
  obtain ⟨A, hA, h₁, hdom⟩ := exists_scalar_dominator L
  let F : CompactlySupportedContinuousMap Torus ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => A f.toContinuousMap
      map_add' := fun f g => map_add A f.toContinuousMap g.toContinuousMap
      map_smul' := fun a f => map_smul A a f.toContinuousMap
      monotone' := fun _ _ h => hA h }
  let μ := RealRMK.rieszMeasure F
  have he (f : C(Torus, ℝ)) : (∫ x, f x ∂μ) = A f :=
    RealRMK.integral_rieszMeasure F ⟨f, .of_compactSpace _⟩
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · have h := (he 1).trans h₁
    simpa only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] using h
  · intro v
    exact (hdom v).trans_eq (he ⟨fun x => ‖v x‖, v.continuous.norm⟩).symm

section Hilbert
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure Torus} [IsFiniteMeasure μ]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem integral_norm_L2 (w : Lp H 2 μ) :
    (∫ x, ‖w x‖ ∂μ) ≤ Real.sqrt (μ.real univ) * ‖w‖ := by
  let h₁ : MemLp (fun _ : Torus => (1:ℝ)) 2 μ := memLp_const 1
  let a := h₁.toLp _
  let b := (Lp.memLp w).norm.toLp _
  have he : (∫ x, ‖w x‖ ∂μ) = ⟪a, b⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁.coeFn_toLp, (Lp.memLp w).norm.coeFn_toLp] with x ha hb
    change ‖w x‖ = ⟪h₁.toLp _ x, (Lp.memLp w).norm.toLp _ x⟫
    rw [ha, hb, Real.inner_apply, one_mul]
  have ha : ‖a‖^2 = μ.real univ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ _ : Torus, (1:ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [h₁.coeFn_toLp] with x hx
        change ⟪h₁.toLp _ x, h₁.toLp _ x⟫ = 1
        rw [hx, Real.inner_apply, mul_one]
      _ = _ := by rw [integral_const, smul_eq_mul, mul_one]
  have hb : ‖b‖ = ‖w‖ := by
    rw [Lp.norm_def w]
    unfold b
    rw [Lp.norm_toLp, eLpNorm_norm w (Lp.memLp w).aestronglyMeasurable]
  rw [he, ← ha, Real.sqrt_sq (norm_nonneg _), ← hb]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

theorem density_of_domination (L : C(Torus, H) →L[ℝ] ℝ)
    (h : ∀ v : C(Torus, H), |L v| ≤ ∫ x, ‖v x‖ ∂μ) :
    ∃ w : Lp H 2 μ, ‖w‖ ≤ Real.sqrt (μ.real univ) ∧
      ∀ v : C(Torus, H), (∫ x, ⟪v x, w x⟫ ∂μ) = L v := by
  let J := (ContinuousMap.toLp 2 μ ℝ : C(Torus, H) →L[ℝ] Lp H 2 μ)
  have hb : dualSize J.toLinearMap L.toLinearMap ≤ ENNReal.ofReal (Real.sqrt (μ.real univ)) := by
    refine dualSize_le_bound (Real.sqrt_nonneg _) fun v => (h v).trans ?_
    have he := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ v
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_norm_L2 (J v))
    filter_upwards [he] with x hx
    exact congrArg norm hx.symm
  obtain ⟨F, hF, hn⟩ := dualSize_extension_le (Real.sqrt_nonneg _) hb
  let w := (InnerProductSpace.toDual ℝ (Lp H 2 μ)).symm F
  refine ⟨w, ?_, fun v => ?_⟩
  · unfold w
    rw [LinearIsometryEquiv.norm_map]
    exact hn
  · have he : ⟪J v, w⟫ = L v :=
      (real_inner_comm _ _).trans (InnerProductSpace.toDual_symm_apply.trans (hF v))
    rw [L2.inner_def] at he
    refine (integral_congr_ae ?_).trans he
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ v] with x hx
    exact congrArg (fun y => ⟪y, w x⟫) hx.symm

end Hilbert


section Polar
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Torus} {w : Torus → H}

theorem abs_integral_inner_le (hw : Integrable w μ) (v : C(Torus, H)) :
    |∫ x, ⟪v x, w x⟫ ∂μ| ≤ (∫ x, ‖w x‖ ∂μ) * ‖v‖ := by
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw.norm.mul_const _) (ae_of_all _ fun x => ?_)
  rw [mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm x) (norm_nonneg _))

theorem norm_le_integral_density {L : C(Torus, H) →L[ℝ] ℝ}
    (hw : Integrable w μ) (h : ∀ v : C(Torus, H), (∫ x, ⟪v x, w x⟫ ∂μ) = L v) :
    ‖L‖ ≤ ∫ x, ‖w x‖ ∂μ := by
  refine L.opNorm_le_bound (integral_nonneg fun _ => norm_nonneg _) fun v => ?_
  rw [← h v, Real.norm_eq_abs]
  exact abs_integral_inner_le hw v

theorem norm_one_ae_of_L2 [IsFiniteMeasure μ] {f : Lp H 2 μ}
    (hm : μ.real univ ≤ ∫ x, ‖f x‖ ∂μ) (hf : ‖f‖ ≤ Real.sqrt (μ.real univ)) :
    ∀ᵐ x ∂μ, ‖f x‖ = 1 := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  have h₂ := (Lp.memLp f).norm.integrable_sq
  have he : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  let g (x : Torus) := ‖f x‖^2 - 2*‖f x‖ + 1
  have hg : Integrable g μ := (h₂.sub (hi.norm.const_mul 2)).add (integrable_const _)
  have hs (x : Torus) : g x = (‖f x‖-1)^2 := by unfold g; ring
  have hn (x : Torus) : 0 ≤ g x := (hs x).symm ▸ sq_nonneg _
  have h0 : (∫ x, g x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    unfold g
    rw [integral_add (f := fun x => ‖f x‖^2 - 2*‖f x‖) (h₂.sub (hi.norm.const_mul 2)) (integrable_const _),
      integral_sub h₂ (hi.norm.const_mul 2), integral_const_mul, he,
      integral_const, smul_eq_mul, mul_one]
    have hsq := pow_le_pow_left₀ (norm_nonneg f) hf 2
    rw [Real.sq_sqrt measureReal_nonneg] at hsq
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hg).mp h0] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((hs x).symm.trans hx))

/-- 由质量相等得到单位方向密度，零泛函对应零测度。 -/
theorem exists_polar_density [CompleteSpace H] (L : C(Torus, H) →L[ℝ] ℝ) :
    ∃ μ : Measure Torus, IsFiniteMeasure μ ∧ μ.real univ = ‖L‖ ∧
      ∃ u : Torus → H, Integrable u μ ∧ (∀ᵐ x ∂μ, ‖u x‖ = 1) ∧
      ∀ v : C(Torus, H), (∫ x, ⟪v x, u x⟫ ∂μ) = L v := by
  obtain ⟨μ, hμ, he, hd⟩ := exists_dominating_measure L
  obtain ⟨w, hw, hv⟩ := density_of_domination L hd
  have hi := (Lp.memLp w).integrable (by norm_num)
  exact ⟨μ, hμ, he, w, hi, norm_one_ae_of_L2
    (he.le.trans (norm_le_integral_density hi hv)) hw, hv⟩

omit [InnerProductSpace ℝ H] in
theorem polar_mass [IsFiniteMeasure μ] (hw : ∀ᵐ x ∂μ, ‖w x‖ = 1) :
    (∫ x, ‖w x‖ ∂μ) = μ.real univ := by
  rw [integral_congr_ae (g := fun _ => (1:ℝ)) hw, integral_const, smul_eq_mul, mul_one]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {J : V →ₗ[ℝ] C(Torus, H)}
  {G : V →ₗ[ℝ] ℝ}

theorem dualSize_le_density (hw : Integrable w μ)
    (h : ∀ v, (∫ x, ⟪J v x, w x⟫ ∂μ) = G v) :
    dualSize J G ≤ ENNReal.ofReal (∫ x, ‖w x‖ ∂μ) := by
  refine dualSize_le_bound (integral_nonneg fun _ => norm_nonneg _) fun v => ?_
  rw [← h v]
  exact abs_integral_inner_le hw _

theorem dualSize_polar_rep [CompleteSpace H] (h : dualSize J G ≠ ∞) :
    ∃ μ : Measure Torus, IsFiniteMeasure μ ∧ μ univ = dualSize J G ∧
      ∃ u : Torus → H, Integrable u μ ∧ (∀ᵐ x ∂μ, ‖u x‖ = 1) ∧
      ∀ v, (∫ x, ⟪J v x, u x⟫ ∂μ) = G v := by
  obtain ⟨L, hL, hn⟩ := dualSize_extension h
  obtain ⟨μ, hμ, he, u, hu, hp, hi⟩ := exists_polar_density L
  refine ⟨μ, hμ, ?_, u, hu, hp, fun v => (hi (J v)).trans (hL v)⟩
  rw [← hn, ← he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ univ)]

end Polar

end CriticalNS.Fourier
