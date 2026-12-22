module

public import CriticalNS.Foundation.Pairing

/-! 动量方程和无散条件在强极限下封闭。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Filter Set
open scoped ENNReal Topology

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def IntegralLimit (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  (∀ n, Integrable (f n) μ) ∧ Integrable g μ ∧
  Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))

theorem IntegralLimit.add {f f' : ℕ → X → ℝ} {g g' : X → ℝ}
    (h : IntegralLimit μ f g) (h' : IntegralLimit μ f' g') :
    IntegralLimit μ (fun n x => f n x + f' n x) (fun x => g x + g' x) := by
  refine ⟨fun n => (h.1 n).add (h'.1 n), h.2.1.add h'.2.1, ?_⟩
  simp only [integral_add (h.1 _) (h'.1 _), integral_add h.2.1 h'.2.1]
  exact h.2.2.add h'.2.2

theorem IntegralLimit.sum {I : Type*} [Fintype I] {f : I → ℕ → X → ℝ} {g : I → X → ℝ}
    (h : ∀ i, IntegralLimit μ (f i) (g i)) :
    IntegralLimit μ (fun n x => ∑ i, f i n x) (fun x => ∑ i, g i x) := by
  refine ⟨fun n => integrable_finsetSum _ (fun i _ => (h i).1 n),
    integrable_finsetSum _ (fun i _ => (h i).2.1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).2.1)]
  refine (tendsto_finsetSum Finset.univ (fun i _ => (h i).2.2)).congr' ?_
  exact Eventually.of_forall fun n =>
    (integral_finsetSum _ (fun i _ => (h i).1 n)).symm

theorem IntegralLimit.zero {f : ℕ → X → ℝ} {g : X → ℝ} (h : IntegralLimit μ f g)
    (hf : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) :
    Integrable g μ ∧ (∫ x, g x ∂μ) = 0 :=
  ⟨h.2.1, tendsto_nhds_unique h.2.2 hf⟩

variable {f : ℕ → X → Vec} {u : X → Vec} {ψ : X → ℝ}

theorem StrongLimit.linearTest (h : StrongLimit μ 2 f u) (i : Axis) (hψ : MemLp ψ 2 μ) :
    IntegralLimit μ (fun n x => f n x i * ψ x) (fun x => u x i * ψ x) :=
  ⟨fun n => (memLp_component (h.1 n) i).integrable_mul hψ,
    (memLp_component h.2.1 i).integrable_mul hψ, h.pair i hψ⟩

theorem StrongLimit.productTest (h : StrongLimit μ 2 f u) (i j : Axis) (hψ : MemLp ψ ∞ μ) :
    IntegralLimit μ (fun n x => f n x i * f n x j * ψ x) (fun x => u x i * u x j * ψ x) :=
  ⟨fun n => ((memLp_component (h.1 n) i).mul (r := 1) (memLp_component (h.1 n) j)).integrable_mul hψ,
    ((memLp_component h.2.1 i).mul (r := 1) (memLp_component h.2.1 j)).integrable_mul hψ,
    h.quadratic i j hψ⟩

end

variable {I : Set ℝ} {v : ℕ → Velocity} {u : Velocity}

theorem divPair_limit (h : StrongLimit (timeSpace I)
    (2 : ℝ≥0∞) (fun n => Function.uncurry (v n)) (Function.uncurry u))
    {ψ : ℝ → Torus → ℝ} (hψ : Test I ψ) :
    IntegralLimit (timeSpace I) (fun n => divPair (v n) ψ) (divPair u ψ) := by
  unfold divPair
  exact IntegralLimit.sum (fun i => h.linearTest i ((hψ.partialX i).memLp 2))

theorem momentumPair_limit (h : StrongLimit (timeSpace I)
    (2 : ℝ≥0∞) (fun n => Function.uncurry (v n)) (Function.uncurry u))
    {φ : Velocity} (hφ : Test I φ) :
    IntegralLimit (timeSpace I) (fun n => momentumPair (v n) φ) (momentumPair u φ) := by
  unfold momentumPair
  exact IntegralLimit.sum fun i =>
    (h.linearTest i ((hφ.linear i).memLp 2)).add (IntegralLimit.sum fun j =>
      h.productTest i j (((hφ.component i).partialX j).memLp ∞))

theorem localL2_of_global (h : MemLp (Function.uncurry u) 2 (timeSpace I)) :
    LocalL2 I u := by
  refine ⟨h.aestronglyMeasurable, fun K _ hk => h.mono_measure ?_⟩
  exact Measure.prod_mono (Measure.restrict_mono hk le_rfl) le_rfl

/-- 逼近列只需满足无散测试，并令动量弱余项趋零。 -/
theorem solvesOn_of_strongLimit (h : StrongLimit (timeSpace I)
    (2 : ℝ≥0∞) (fun n => Function.uncurry (v n)) (Function.uncurry u))
    (hd : ∀ ψ : ℝ → Torus → ℝ, Test I ψ →
      Tendsto (fun n => ∫ z, divPair (v n) ψ z ∂timeSpace I) atTop (𝓝 0))
    (hm : ∀ φ : Velocity, Test I φ → SolenoidalTest φ →
      Tendsto (fun n => ∫ z, momentumPair (v n) φ z ∂timeSpace I) atTop (𝓝 0)) :
    SolvesOn I u :=
  ⟨localL2_of_global h.2.1, fun _ hψ => (divPair_limit h hψ).zero (hd _ hψ),
    fun _ hφ hs => (momentumPair_limit h hφ).zero (hm _ hφ hs)⟩

/-- 仅在测试函数有贡献的时间片上取速度。 -/
theorem LocalL2.truncate {ψ : ℝ → Torus → ℝ} (h : LocalL2 I u) (hψ : Test I ψ) :
    ∃ f : ℝ × Torus → Vec, MemLp f 2 (timeSpace I) ∧
      ∀ z, f z = u z.1 z.2 ∨ ψ z.1 z.2 = 0 := by
  obtain ⟨K, hk, hi, hz⟩ := hψ.compact_time
  let S := K ×ˢ (univ : Set Torus)
  have hs : MeasurableSet S := hk.measurableSet.prod MeasurableSet.univ
  refine ⟨S.indicator (Function.uncurry u),
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr ?_, ?_⟩
  · unfold timeSpace S
    rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict hk.measurableSet,
      inter_eq_left.mpr hi]
    exact h.memLp_compact K hk hi
  · intro z
    by_cases hx : z.1 ∈ K
    · exact Or.inl (indicator_of_mem (show z ∈ S from ⟨hx, trivial⟩) _)
    · exact Or.inr (hz _ hx _)

theorem LocalL2.linearTest {ψ : ℝ → Torus → ℝ} (h : LocalL2 I u) (i : Axis)
    (hψ : Test I ψ) :
    Integrable (fun z : ℝ × Torus => u z.1 z.2 i * ψ z.1 z.2) (timeSpace I) := by
  obtain ⟨f, hf, he⟩ := h.truncate hψ
  refine ((memLp_component hf i).integrable_mul (hψ.memLp 2)).congr (ae_of_all _ fun z => ?_)
  rcases he z with hz | hz <;> simp [Function.uncurry, hz]

theorem LocalL2.productTest {ψ : ℝ → Torus → ℝ} (h : LocalL2 I u) (i j : Axis)
    (hψ : Test I ψ) :
    Integrable (fun z : ℝ × Torus => u z.1 z.2 i * u z.1 z.2 j * ψ z.1 z.2)
      (timeSpace I) := by
  obtain ⟨f, hf, he⟩ := h.truncate hψ
  refine (((memLp_component hf i).mul (r := 1) (memLp_component hf j)).integrable_mul
    (hψ.memLp ∞)).congr (ae_of_all _ fun z => ?_)
  rcases he z with hz | hz <;> simp [Function.uncurry, hz]

theorem LocalL2.integrable_divPair (h : LocalL2 I u) {ψ : ℝ → Torus → ℝ} (hψ : Test I ψ) :
    Integrable (divPair u ψ) (timeSpace I) :=
  integrable_finsetSum _ fun i _ => h.linearTest i (hψ.partialX i)

theorem LocalL2.integrable_momentumPair (h : LocalL2 I u) {φ : Velocity} (hφ : Test I φ) :
    Integrable (momentumPair u φ) (timeSpace I) :=
  integrable_finsetSum _ fun i _ =>
    (h.linearTest i (hφ.linear i)).add (integrable_finsetSum _ fun j _ =>
      h.productTest i j ((hφ.component i).partialX j))

/-- 陈述中的显式可积性不增添任何解的假设。 -/
theorem solvesOn_iff :
    SolvesOn I u ↔ LocalL2 I u ∧
      (∀ ψ : ℝ → Torus → ℝ, Test I ψ → (∫ z, divPair u ψ z ∂timeSpace I) = 0) ∧
      (∀ φ : Velocity, Test I φ → SolenoidalTest φ →
        (∫ z, momentumPair u φ z ∂timeSpace I) = 0) := by
  constructor
  · rintro ⟨hu, hd, hm⟩
    exact ⟨hu, fun ψ hψ => (hd ψ hψ).2, fun φ hφ hs => (hm φ hφ hs).2⟩
  · rintro ⟨hu, hd, hm⟩
    exact ⟨hu, fun ψ hψ => ⟨hu.integrable_divPair hψ, hd ψ hψ⟩,
      fun φ hφ hs => ⟨hu.integrable_momentumPair hφ, hm φ hφ hs⟩⟩


end CriticalNS
