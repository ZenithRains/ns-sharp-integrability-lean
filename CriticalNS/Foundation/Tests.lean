module

public import CriticalNS.Foundation.Profile
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! 从周期提升得到环面上真实连续的测试函数及导数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal

theorem project_add (x y : Axis → ℝ) : project (x + y) = project x + project y := by
  ext i
  exact AddCircle.coe_add 1 (x i) (y i)

theorem project_surjective : Function.Surjective project := by
  let f : Axis → ℝ → UnitAddCircle := fun _ y => (y : UnitAddCircle)
  exact Function.Surjective.piMap (f := f)
    (fun _ => QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)))

theorem project_continuous : Continuous project :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

theorem project_open : IsOpenMap project := by
  let f : Axis → ℝ → UnitAddCircle := fun _ y => (y : UnitAddCircle)
  exact IsOpenMap.piMap (f := f)
    (fun _ => QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))
    (Eventually.of_forall fun _ =>
      QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)))

theorem project_quotient : Topology.IsQuotientMap project :=
  project_open.isQuotientMap project_continuous project_surjective

theorem time_project_quotient :
    Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) project) := by
  apply (IsOpenMap.id.prodMap project_open).isQuotientMap
  · exact continuous_id.prodMap project_continuous
  · rintro ⟨t, x⟩
    obtain ⟨y, rfl⟩ := project_surjective x
    exact ⟨(t, y), rfl⟩

theorem smooth_line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (h : ContDiff ℝ ∞ f) (v : X) :
    ContDiff ℝ ∞ (fun x => deriv (fun a : ℝ => f (x + a • v)) 0) := by
  change ContDiff ℝ ∞ (fun x => lineDeriv ℝ f x v)
  have hd := h.differentiable (by simp)
  simp_rw [hd.differentiableAt.lineDeriv_eq_fderiv]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem single_direction (i : Axis) (a : ℝ) :
    a • (Pi.single i 1 : Axis → ℝ) = Pi.single i a := by
  ext k
  by_cases h : k = i <;> simp [h]

theorem SmoothScalar.continuous {f : Torus → ℝ} (hf : SmoothScalar f) : Continuous f :=
  project_quotient.continuous_iff.mpr (ContDiff.continuous hf)

theorem SmoothScalar.partialX {f : Torus → ℝ} (hf : SmoothScalar f) (i : Axis) :
    SmoothScalar (CriticalNS.partialX i f) := by
  have h := smooth_line hf (Pi.single i 1)
  simp_rw [single_direction, project_add] at h
  exact h

theorem SmoothScalar.memLp {f : Torus → ℝ} (hf : SmoothScalar f) (p : ℝ≥0∞) :
    MemLp f p dx :=
  hf.continuous.memLp_of_hasCompactSupport (isClosed_tsupport f).isCompact

theorem Test.continuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {φ : ℝ → Torus → F} (h : Test I φ) :
    Continuous (Function.uncurry φ) :=
  time_project_quotient.continuous_iff.mpr h.1.continuous

theorem Test.component {I : Set ℝ} {φ : Velocity} (h : Test I φ) (i : Axis) :
    Test I (fun t x => φ t x i) := by
  obtain ⟨hd, K, hk, hi, hz⟩ := h
  refine ⟨?_, K, hk, hi, fun t ht x => by simp [hz t ht x]⟩
  exact (EuclideanSpace.proj i).contDiff.comp hd

theorem Test.partialX {I : Set ℝ} {f : ℝ → Torus → ℝ} (hf : Test I f) (i : Axis) :
    Test I (fun t => CriticalNS.partialX i (f t)) := by
  obtain ⟨hd, K, hk, hi, hz⟩ := hf
  refine ⟨?_, K, hk, hi, ?_⟩
  · have h := smooth_line hd (0, Pi.single i 1)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero, single_direction, project_add] at h
    exact h
  · intro t ht x
    simp [CriticalNS.partialX, hz t ht]

theorem Test.timeDeriv {I : Set ℝ} {f : ℝ → Torus → ℝ} (hf : Test I f) :
    Test I (fun t x => deriv (fun s => f s x) t) := by
  obtain ⟨hd, K, hk, hi, hz⟩ := hf
  refine ⟨?_, K, hk, hi, ?_⟩
  · have h := smooth_line hd (1, 0)
    have he (x : Torus) (t : ℝ) :
        deriv (fun a => f (t + a) x) 0 = deriv (fun s => f s x) t := by
      simpa using deriv_comp_const_add (fun s => f s x) t 0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero, smul_eq_mul, mul_one, he] at h
    exact h
  · intro t ht x
    have he : (fun s => f s x) =ᶠ[𝓝 t] (fun _ => 0) :=
      (hk.isClosed.isOpen_compl.eventually_mem ht).mono (fun s hs => hz s hs x)
    dsimp only
    rw [he.deriv_eq, deriv_const]

theorem Test.add {I : Set ℝ} {f g : ℝ → Torus → ℝ} (hf : Test I f) (hg : Test I g) :
    Test I (fun t x => f t x + g t x) := by
  obtain ⟨hf, A, ha, hi, hf0⟩ := hf
  obtain ⟨hg, B, hb, hj, hg0⟩ := hg
  refine ⟨hf.add hg, A ∪ B, ha.union hb, union_subset hi hj, ?_⟩
  intro t ht x
  dsimp only
  rw [hf0 t (fun h => ht (Or.inl h)), hg0 t (fun h => ht (Or.inr h)), zero_add]

theorem Test.laplacianX {I : Set ℝ} {f : ℝ → Torus → ℝ} (hf : Test I f) :
    Test I (fun t => CriticalNS.laplacianX (f t)) := by
  change Test I (fun t x => ∑ i : Fin 3, CriticalNS.partialX i (CriticalNS.partialX i (f t)) x)
  simp only [Fin.sum_univ_three]
  exact (((hf.partialX 0).partialX 0).add ((hf.partialX 1).partialX 1)).add
    ((hf.partialX 2).partialX 2)

theorem Test.linear {I : Set ℝ} {φ : Velocity} (h : Test I φ) (i : Axis) :
    Test I (fun t x => deriv (fun r => φ r x i) t +
      CriticalNS.laplacianX (fun y => φ t y i) x) :=
  (h.component i).timeDeriv.add (h.component i).laplacianX

theorem Test.compact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {φ : ℝ → Torus → F} (h : Test I φ) :
    HasCompactSupport (Function.uncurry φ) := by
  obtain ⟨_, K, hk, _, hz⟩ := h
  refine (hk.prod (isCompact_univ (X := Torus))).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal ?_ (hk.isClosed.prod isClosed_univ))
  exact fun z hz' => ⟨by by_contra hn; exact hz' (hz z.1 hn z.2), trivial⟩

instance timeSpace_finiteOnCompacts (I : Set ℝ) : IsFiniteMeasureOnCompacts (timeSpace I) := by
  unfold timeSpace
  infer_instance

theorem Test.memLp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {φ : ℝ → Torus → F} (h : Test I φ) (p : ℝ≥0∞) :
    MemLp (Function.uncurry φ) p (timeSpace I) :=
  h.continuous.memLp_of_hasCompactSupport h.compact


end CriticalNS
