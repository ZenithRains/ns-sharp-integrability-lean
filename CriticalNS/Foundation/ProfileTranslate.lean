module

public import CriticalNS.Foundation.ProjectionSymmetry
public import CriticalNS.Foundation.Tests

/-! 空间平移保持方程中全部可积性、时间支撑、弱偏导及分布函数。中心移动作用于开球的闭包。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter Fourier
open scoped Topology ENNReal ContDiff

variable {E : ℝ → ℝ} {u v : Velocity} {f g : Slice} {p c : ℝ} {I : Set ℝ}

theorem dx_translate (a : Torus) : MeasurePreserving (fun x => x + a) dx dx := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  exact measurePreserving_add_right dx a

theorem timeSpace_translate (I : Set ℝ) (a : Torus) :
    MeasurePreserving (Prod.map id (fun x => x + a)) (timeSpace I) (timeSpace I) :=
  (MeasurePreserving.id (volume.restrict I)).prod (dx_translate a)

theorem Test.translate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → Torus → F} (h : Test I φ) (a : Torus) :
    Test I (fun t x => φ t (x+a)) := by
  obtain ⟨hf,K,hK,hI,hz⟩ := h
  refine ⟨?_,K,hK,hI,fun t ht x => hz t ht (x+a)⟩
  obtain ⟨b,rfl⟩ := project_surjective a
  simp_rw [← project_add]
  exact ContDiff.comp (g := fun z : ℝ × (Axis → ℝ) => φ z.1 (project z.2))
    (f := fun z : ℝ × (Axis → ℝ) => (z.1,z.2+b)) hf
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))

theorem SolenoidalTest.translate (h : SolenoidalTest v) (a : Torus) :
    SolenoidalTest (fun t x => v t (x+a)) := by
  intro t x
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h t (x+a))
  exact congrFun (partialX_translate (fun y => v t y i) a i) x

theorem LocalL2.translate (h : LocalL2 I u) (a : Torus) :
    LocalL2 I (fun t x => u t (x+a)) :=
  ⟨h.aestronglyMeasurable.comp_measurePreserving (timeSpace_translate I a),
    fun K hK hI => (h.memLp_compact K hK hI).comp_measurePreserving (timeSpace_translate K a)⟩

theorem divPair_translate (u : Velocity) (ψ : ℝ → Torus → ℝ) (a : Torus) :
    divPair (fun t x => u t (x+a)) ψ =
      divPair u (fun t x => ψ t (x + -a)) ∘ Prod.map id (fun x => x + a) := by
  funext z
  simp only [Function.comp_apply,divPair,Prod.map_fst,Prod.map_snd,id_eq,
    partialX_translate,add_neg_cancel_right]

theorem momentumPair_translate (u φ : Velocity) (a : Torus) :
    momentumPair (fun t x => u t (x+a)) φ =
      momentumPair u (fun t x => φ t (x + -a)) ∘ Prod.map id (fun x => x + a) := by
  funext z
  have hx (i j : Axis) := partialX_translate (fun x => φ z.1 x i) (-a) j
  have hΔ (i : Axis) := laplacianX_translate (fun x => φ z.1 x i) (-a)
  simp only [Function.comp_apply,momentumPair,Prod.map_fst,Prod.map_snd,id_eq,
    hx,hΔ,add_neg_cancel_right]

theorem timeSpace_translate_pair {f : ℝ × Torus → ℝ}
    (h : Integrable f (timeSpace I) ∧ (∫ z, f z ∂timeSpace I) = 0) (a : Torus) :
    let g := f ∘ Prod.map id (fun x => x + a)
    Integrable g (timeSpace I) ∧ (∫ z, g z ∂timeSpace I) = 0 := by
  have hp := timeSpace_translate I a
  have he : MeasurableEmbedding (fun x => x + a) := (MeasurableEquiv.addRight a).measurableEmbedding
  exact ⟨hp.integrable_comp_of_integrable h.1,
    (hp.integral_comp (MeasurableEmbedding.id.prodMap he) f).trans h.2⟩

theorem SolvesOn.translate (h : SolvesOn I u) (a : Torus) :
    SolvesOn I (fun t x => u t (x+a)) := by
  refine ⟨h.local_l2.translate a,?_,?_⟩
  · intro ψ hψ
    rw [divPair_translate]
    exact timeSpace_translate_pair (h.div_free _ (hψ.translate (-a))) a
  · intro φ hφ hd
    rw [momentumPair_translate]
    exact timeSpace_translate_pair (h.momentum _ (hφ.translate (-a)) (hd.translate (-a))) a

theorem MeanZero.translate (h : MeanZero u) (a : Torus) :
    MeanZero (fun t x => u t (x+a)) := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  exact fun t => (integral_add_right_eq_self (u t) a).trans (h t)

theorem energy_translate (u : Velocity) (a : Torus) (t : ℝ) :
    energy (fun s x => u s (x+a)) t = energy u t := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  exact integral_add_right_eq_self (fun x => ‖u t x‖ ^ 2) a

theorem atRest_translate_iff (u : Slice) (a : Torus) :
    AtRest (fun x => u (x+a)) ↔ AtRest u := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  unfold AtRest Filter.EventuallyEq
  rw [ae_iff,ae_iff]
  change dx ((fun x => x+a) ⁻¹' {x | ¬u x = 0}) = 0 ↔ dx {x | ¬u x = 0} = 0
  rw [measure_preimage_add_right]

theorem timeSupport_translate (u : Velocity) (a : Torus) :
    timeSupport (fun t x => u t (x+a)) = timeSupport u := by
  simp only [timeSupport,atRest_translate_iff]

theorem ContinuousLp.translate (h : ContinuousLp p u) (a : Torus) :
    ContinuousLp p (fun t x => u t (x+a)) := by
  refine ⟨fun t => (h.memLp t).comp_measurePreserving (dx_translate a),fun t => ?_⟩
  have he (s : ℝ) : eLpNorm ((fun x => u s (x+a)) - (fun x => u t (x+a))) (ENNReal.ofReal p) dx =
      eLpNorm (u s - u t) (ENNReal.ofReal p) dx :=
    eLpNorm_comp_measurePreserving ((h.memLp s).sub (h.memLp t)).aestronglyMeasurable (dx_translate a)
  simp_rw [he]
  exact h.tendsto t

theorem WeakPartial.translate {i : Axis} (h : WeakPartial i f g) (a : Torus) :
    WeakPartial i (fun x => f (x+a)) (fun x => g (x+a)) := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  intro j ψ hψ
  rw [integral_translate_mul_partialX,← h j _ (smooth_translate hψ (-a)),
    ← integral_add_right_eq_self (fun x => g x j * ψ (x + -a)) a]
  simp only [add_neg_cancel_right]

theorem ContinuousW1p.translate (h : ContinuousW1p p u) (a : Torus) :
    ContinuousW1p p (fun t x => u t (x+a)) := by
  refine ⟨h.continuous_lp.translate a,fun i => ?_⟩
  obtain ⟨g,hg,hd⟩ := h.weak_partials i
  exact ⟨_,hg.translate a,fun t => (hd t).translate a⟩

theorem superlevel_translate (f : Slice) (a : Torus) (r : ℝ) :
    superlevel (fun x => f (x+a)) r = superlevel f r := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  exact congrArg ENNReal.toReal (measure_preimage_add_right dx a {x | r < ‖f x‖})

theorem weakThreeBound_translate_iff (f : Slice) (a : Torus) (C : ℝ) :
    WeakThreeBound (fun x => f (x+a)) C ↔ WeakThreeBound f C := by
  simp only [WeakThreeBound,superlevel_translate]

theorem WeakThree.translate (h : WeakThree f) (a : Torus) :
    WeakThree (fun x => f (x+a)) := by
  obtain ⟨hm,C,hC⟩ := h
  exact ⟨hm.comp_measurePreserving (dx_translate a),C,(weakThreeBound_translate_iff f a C).mpr hC⟩

theorem weakThree_translate_iff (f : Slice) (a : Torus) :
    WeakThree (fun x => f (x+a)) ↔ WeakThree f :=
  ⟨fun h => by simpa only [neg_add_cancel_right] using h.translate (-a),fun h => h.translate a⟩

theorem Profile.translate (h : Profile E u) (a : Torus) :
    Profile E (fun t x => u t (x+a)) := by
  obtain ⟨hs,hm,he,ht,hq,hp,hw⟩ := h
  exact ⟨hs.translate a,hm.translate a,fun t => (energy_translate u a t).trans (he t),
    (timeSupport_translate u a).trans ht,fun q h h' => (hq q h h').translate a,
    fun p h h' => (hp p h h').translate a,fun t h => mt (weakThree_translate_iff (u t) a).mp (hw t h)⟩

theorem curlSupport_translate_subset {r : ℝ} {y : Torus}
    (h : curlSupport f ⊆ closure {x | flatDist x y < r}) (a : Torus) :
    curlSupport (fun x => f (x+a)) ⊆ closure {x | flatDist x (y-a) < r} := by
  have ht : MapsTo (fun x => x-a) {x | flatDist x y < r} {x | flatDist x (y-a) < r} := by
    intro x hx
    exact (flatDist_sub x y a).trans_lt hx
  intro x hx
  have hu := h ((mem_curlSupport_translate_iff f a x).mp hx)
  simpa only [add_sub_cancel_right] using ht.closure (continuous_id.sub continuous_const) hu

theorem Profile.at_center (h : Profile E u)
    (hs : ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x 0 < c * Real.sqrt (E t)})
    (x₀ : Torus) :
    let v := fun t x => u t (x-x₀)
    Profile E v ∧ ∀ t, curlSupport (v t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (E t)} := by
  intro v
  refine ⟨by simpa only [v,sub_eq_add_neg] using h.translate (-x₀),fun t => ?_⟩
  simpa only [v,sub_eq_add_neg,neg_neg,zero_add] using curlSupport_translate_subset (hs t) (-x₀)

theorem localized_of_centered
    (h : ∀ E : ℝ → ℝ, LipEnergy E → ∀ c : ℝ, 0 < c →
      c * Real.sqrt (1 + supEnergy E) < 1 / 40 →
      ∃ u : Velocity, Profile E u ∧
        ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x 0 < c * Real.sqrt (E t)})
    (E : ℝ → ℝ) (hE : LipEnergy E) (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (E t)} := by
  obtain ⟨b, hb, hbc, hs⟩ := small_coefficient (1 + supEnergy E) c hc
  obtain ⟨u, hu, hcurl⟩ := h E hE b hb hs
  obtain ⟨hu', hcurl'⟩ := hu.at_center hcurl x₀
  refine ⟨_, hu', fun t => (hcurl' t).trans (closure_mono ?_)⟩
  exact fun _ hx => lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right hbc (Real.sqrt_nonneg _))

end CriticalNS
