module

public import CriticalNS.Correction.WindowPrice
public import CriticalNS.Vortex.PrimaryBudget
public import CriticalNS.Correction.DampedSelected
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 补偿振幅不依赖方向或起点。空主律的非空类型不在概率支撑，
将这类无效输入也延拓为零主权重，保证整个选项空间上连续。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Directions
open scoped NNReal ENNReal

variable {ι : Type*} {D τ η Q K Lₑ L₀ : ℝ} {d : ι → ℝ}
    {e g : ℝ → ℝ} {L T : ℝ≥0} {j : ℤ}

def activeCell (e : ℝ → ℝ) (j : ℤ) := ∃ t : ℝ, |t-j| ≤ 1/2 ∧ 2 < e t

def choiceLength (Q : ℝ) (d : ι → ℝ) : Unit ⊕ ι → ℝ :=
  Sum.elim (fun _ => 0) (fun i => travelLength Q (d i))

def cellWeight (Q : ℝ) (d : ι → ℝ) (e : ℝ → ℝ) (j : ℤ) (i : Unit ⊕ ι) : ℝ :=
  open Classical in
  if activeCell e j then Pulse.weight orbitCount CV amplitudeFactor (choiceLength Q d i) else 0

def cellAmp (Q : ℝ) (d : ι → ℝ) (τ η : ℝ) (e g : ℝ → ℝ) (j : ℤ)
    (i : Unit ⊕ ι) : ℝ → ℝ :=
  localAmp orbitCount CV τ η e g j (cellWeight Q d e j i)

theorem choiceLength_mem (Q : ℝ) (hd : ∀ i, 0 < d i) (i : Unit ⊕ ι) :
    choiceLength Q d i ∈ Icc (0:ℝ) 1 := by
  cases i with
  | inl => exact ⟨le_rfl,zero_le_one⟩
  | inr a => exact travelLength_unit Q (hd a)

theorem cellWeight_active {i : Unit ⊕ ι} (hi : cellWeight Q d e j i ≠ 0) :
    activeCell e j := by
  by_contra h
  exact hi (by simp [cellWeight,h])

theorem cellWeight_small (Q : ℝ) (hd : ∀ i, 0 < d i) (e : ℝ → ℝ)
    (j : ℤ) (i : Unit ⊕ ι) : cellWeight Q d e j i ∈ Icc (0:ℝ) (1/16) := by
  unfold cellWeight
  split
  · exact small_weight orbitCount_eq.le CV_pos (choiceLength_mem Q hd i)
      ⟨amplitudeFactor_pos.le, le_rfl⟩
  · exact ⟨le_rfl,by norm_num⟩

theorem cellWeight_exact {i : Unit ⊕ ι} (h : activeCell e j ∨ i = Sum.inl ()) :
    cellWeight Q d e j i = Pulse.weight orbitCount CV amplitudeFactor (choiceLength Q d i) := by
  rcases h with h|rfl
  · simp [cellWeight,h]
  · simp [cellWeight,choiceLength,Pulse.weight]

def orbitHeight := Pulse.coefficient orbitCount CV * √10
def orbitLip (T K Lₑ L₀ η L : ℝ) :=
  ampCost orbitCount CV T (fillCost K Lₑ L₀ η (1/16) L)

theorem cellAmp_size (ht : 0 < τ) (hη : 0 < η) (hd : ∀ i, 0 < d i)
    (hg : ∀ s, g s ≤ 10) (Q : ℝ) (e : ℝ → ℝ) (j : ℤ) (i : Unit ⊕ ι) (t : ℝ) :
    0 ≤ cellAmp Q d τ η e g j i t ∧ |cellAmp Q d τ η e g j i t| ≤ orbitHeight/τ :=
  localAmp_bound orbitCount_pos CV_pos ht hη (cellWeight_small Q hd e j i).1 e j hg t

theorem cellAmp_lip (ht : 0 < τ) (hη : 0 < η) (hs : η ≤ 1/16)
    (hk : 0 ≤ K) (hK : ∀ s t, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (hL : LipschitzWith L (fun s => primaryWindow s ^ 2)) (hT : LipschitzWith T window)
    (hd : ∀ i, 0 < d i)
    (hg : ∀ s, min (e s) 1 ≤ g s ∧ g s ≤ 10 ∧ (e s ≤ 1 → g s = e s))
    (he : ∀ s t, |e s - e t| ≤ Lₑ * |s-t|) (he' : Lₑ ≤ 1/4)
    (h₀ : ∀ s t, |g s - g t| ≤ L₀ * |s-t|) (Q : ℝ) (j : ℤ) (i : Unit ⊕ ι) :
    LipschitzWith (orbitLip T K Lₑ L₀ η L / τ^2).toNNReal (cellAmp Q d τ η e g j i) := by
  have h0 : 0 ≤ L₀ := by simpa using (abs_nonneg _).trans (h₀ 1 0)
  have h1 : 0 ≤ Lₑ := by simpa using (abs_nonneg _).trans (he 1 0)
  have hw := cellWeight_small Q hd e j i
  refine localAmp_lip orbitCount_pos CV_pos ht hη hw.1 hT (fun s => (hg s).2.1)
    (H := fillCost K Lₑ L₀ η (1/16) L) (by unfold fillCost; positivity) ?_
  intro s t
  refine (localFill_lip hη hs hk hK hL hw hg he he' h₀ cellWeight_active s t).trans ?_
  unfold fillCost
  gcongr
  exact hw.2


theorem cellAmp_ends (ht : 0 < τ) (Q η : ℝ) (d : ι → ℝ) (e g : ℝ → ℝ) (j : ℤ)
    (i : Unit ⊕ ι) :
    cellAmp Q d τ η e g j i (τ*j - 2*τ/3) = 0 ∧
    cellAmp Q d τ η e g j i (τ*j + 2*τ/3) = 0 := localAmp_ends ht j

open ChoiceSpace

theorem blank_support [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] {o : OptionSpace ι}
    (ho : o ∈ (optionLaw (Measure.dirac blank)).support) : kind o.1 = Sum.inl () := by
  have hc : IsClosed {o : Primary ι | kind o = Sum.inl ()} :=
    isClosed_eq kind_continuous continuous_const
  have hm := hc.measurableSet
  have hb : ∀ᵐ p ∂(Measure.dirac (blank : Primary ι)), kind p = Sum.inl () :=
    (ae_dirac_iff (a := (blank : Primary ι)) hm).mpr rfl
  have h : ∀ᵐ p ∂(optionLaw (Measure.dirac (blank : Primary ι))).map Prod.fst,
      kind p = Sum.inl () := by
    rw [optionLaw,Measure.map_fst_prod,measure_univ,one_smul,orbitLaw,completeLaw,ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hb _,Measure.ae_smul_measure hb _⟩
  exact Measure.support_subset_of_isClosed (hc.preimage continuous_fst)
    ((ae_map_iff measurable_fst.aemeasurable hm).mp h) ho

theorem supported_weight [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] {o : OptionSpace ι} {μ : Measure (Primary ι)}
    (hblank : ¬activeCell e j → μ = Measure.dirac blank)
    (ho : o ∈ (optionLaw μ).support) (Q : ℝ) (d : ι → ℝ) :
    cellWeight Q d e j (kind o.1) =
      Pulse.weight orbitCount CV amplitudeFactor (choiceLength Q d (kind o.1)) := by
  apply cellWeight_exact
  by_cases h : activeCell e j
  · exact Or.inl h
  · rw [hblank h] at ho
    exact Or.inr (blank_support ho)


end CriticalNS.Scheme
