module

public import CriticalNS.Iteration.GridSelection
public import CriticalNS.Transport.EnergyStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 在选中的真实轨道上同时计算主脉冲和补偿脉冲的名义能量，并找出每个高能时刻的大补偿振幅。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale Energy Directions ChoiceSpace
variable {ι : Type} {J : Finset ℤ} {T b a γ Q : ℝ} {E G : ℝ → ℝ} {d : ι → ℝ}

def selectedKind (z : ↥J → OptionSpace ι) (j : ℤ) : Unit ⊕ ι :=
  if h : j ∈ J then kind (z ⟨j,h⟩).1 else Sum.inl ()

theorem selectedKind_eq (z : ↥J → OptionSpace ι) (j : ↥J) :
    selectedKind z j = kind (z j).1 := by simp [selectedKind,j.property]

theorem sum_selected (z : ↥J → OptionSpace ι) (f : ℤ → Unit ⊕ ι → ℝ) :
    (∑ j : ↥J, f j (kind (z j).1)) = ∑ j ∈ J, f j (selectedKind z j) := by
  rw [← J.sum_attach]
  simp_rw [selectedKind_eq]
  rfl

def primaryNominal (Q : ℝ) (d : ι → ℝ) (b s : ℝ) (j : ℤ) (i : Unit ⊕ ι) :=
  let l := choiceLength Q d i
  nominal orbitCount CV (primaryRadius amplitudeFactor (τ b) l)
    (primaryAmp l (τ b) (primaryWindow (s-j)))

def compensationNominal (Q : ℝ) (d : ι → ℝ) (b a γ : ℝ) (E G : ℝ → ℝ)
    (s : ℝ) (j : ℤ) (i : Unit ⊕ ι) :=
  nominal orbitCount CV b⁻¹
    (cellAmp Q d (τ b) (η b γ) (energyAt E b a) G j i (τ b * s))

theorem selected_primary [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] (hb : 0 < b) (hd : ∀ i, 0 < d i) (Q : ℝ)
    {μ : ↥J → Measure (Primary ι)} {z : ↥J → OptionSpace ι} {e : ℝ → ℝ}
    (hblank : ∀ j : ↥J, ¬activeCell e j → μ j = Measure.dirac blank)
    (hz : ∀ j, z j ∈ (optionLaw (μ j)).support) (s : ℝ) :
    (∑ j : ↥J, primaryNominal Q d b s j (kind (z j).1)) =
      primary J (fun j => cellWeight Q d e j (selectedKind z j)) s := by
  rw [sum_selected z (primaryNominal Q d b s)]
  let l := fun j => choiceLength Q d (selectedKind z j)
  refine (primary_summed amplitudeFactor_pos (τ_pos hb) orbitCount CV J l
    (fun j _ => (choiceLength_mem Q hd _).1) s).trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  have he := supported_weight (hblank ⟨j,hj⟩) (hz ⟨j,hj⟩) Q d
  have hk : selectedKind z j = kind (z ⟨j,hj⟩).1 := selectedKind_eq z ⟨j,hj⟩
  dsimp only [l]
  rw [hk,he]

theorem cellAmp_global (hb : 0 < b) (z : ↥J → OptionSpace ι) {j : ℤ} (hj : j ∈ J)
    (Q : ℝ) (d : ι → ℝ) (γ : ℝ) (e G : ℝ → ℝ) (s : ℝ) :
    cellAmp Q d (τ b) (η b γ) e G j (selectedKind z j) (τ b * s) =
    compAmp orbitCount CV (τ b)
      (fillValue (η b γ) e G J (fun j => cellWeight Q d e j (selectedKind z j)) s)
      window s j := by
  have h := localAmp_eq_global hj (fun j => cellWeight Q d e j (selectedKind z j))
    orbitCount CV (τ b) (η b γ) e G (τ b*s)
  rw [mul_div_cancel_left₀ _ (τ_pos hb).ne'] at h
  exact h


theorem selected_compensation (hb : 0 < b) (z : ↥J → OptionSpace ι) (Q : ℝ) (d : ι → ℝ)
    (a γ : ℝ) (E G : ℝ → ℝ) (s : ℝ) :
    let e := energyAt E b a
    let w := fun j => cellWeight Q d e j (selectedKind z j)
    (∑ j : ↥J, compensationNominal Q d b a γ E G s j (kind (z j).1)) =
      ∑ j ∈ J, nominal orbitCount CV b⁻¹
        (compAmp orbitCount CV (τ b) (fillValue (η b γ) e G J w s) window s j) := by
  intro e w
  rw [sum_selected z (compensationNominal Q d b a γ E G s)]
  exact Finset.sum_congr rfl fun j hj => congrArg (nominal orbitCount CV b⁻¹)
    (cellAmp_global hb z hj Q d γ e G s)

theorem grid_nominal [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i)
    (Q : ℝ) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hs : η b γ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    {s v : ℝ} (hg : gap (E (spacing b a * s)) a v)
    (hG : G s = (E (spacing b a * s)-v)/a)
    {μ : ↥(timeCells (T/spacing b a)) → Measure (Primary ι)}
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace ι}
    (hblank : ∀ j : ↥(timeCells (T/spacing b a)),
      ¬activeCell (energyAt E b a) j → μ j = Measure.dirac blank)
    (hz : ∀ j, z j ∈ (optionLaw (μ j)).support) :
    (∑ j : ↥(timeCells (T/spacing b a)),
      (primaryNominal Q d b s j (kind (z j).1) +
        compensationNominal Q d b a γ E G s j (kind (z j).1))) =
      Energy.target (η b γ) (energyAt E b a s) (G s) ^ 2 := by
  let J := timeCells (T/spacing b a)
  let w := fun j => cellWeight Q d (energyAt E b a) j (selectedKind z j)
  have heq : grid (T/spacing b a) = J := (timeCells_eq _).symm
  have h := cell_balance (w := w) hT hb ha orbitCount_pos CV_pos hs he hg hG
    (fun j _ => cellWeight_small Q hd _ _ _) (fun _ _ hw => cellWeight_active hw)
  dsimp only at h
  rw [heq] at h
  rw [Finset.sum_add_distrib,selected_primary hb hd Q hblank hz,selected_compensation hb]
  exact h

theorem grid_active (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i)
    (Q : ℝ) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hs : η b γ ≤ 1/16)
    {s : ℝ} (he : 1 ≤ energyAt E b a s) (hG : min (energyAt E b a s) 1 ≤ G s)
    (z : ↥(timeCells (T/spacing b a)) → OptionSpace ι) :
    ∃ j : ↥(timeCells (T/spacing b a)), Pulse.coefficient orbitCount CV / 4 * (τ b)⁻¹ ≤
      cellAmp Q d (τ b) (η b γ) (energyAt E b a) G j (kind (z j).1) (τ b * s) := by
  let J := timeCells (T/spacing b a)
  let w := fun j => cellWeight Q d (energyAt E b a) j (selectedKind z j)
  have hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16) := fun j _ => cellWeight_small Q hd _ _ _
  obtain ⟨j,hj,hj'⟩ := active_compensation hT hb ha orbitCount_pos CV_pos hs hG he
    (primary_small hw s).2
  rw [← timeCells_eq] at hj
  refine ⟨⟨j,hj⟩,?_⟩
  rw [← selectedKind_eq,cellAmp_global hb z hj]
  exact hj'


end CriticalNS.Scheme
