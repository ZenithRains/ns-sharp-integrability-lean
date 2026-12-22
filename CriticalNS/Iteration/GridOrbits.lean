module

public import CriticalNS.Iteration.GridEnergy
public import CriticalNS.Iteration.OrbitPulseFamily
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 选项的两条实际脉冲。单元时间为 s，当前单位时间为 t = τ b * s，
所有路径和振幅均对 t 求导。主选项为空的单元只保留补偿轨道。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

/-- false 代表主脉冲，true 代表补偿脉冲。 -/
abbrev GridIndex (J : Finset ℤ) := ↥J × Bool

def gridStart (b : ℝ) (i : GridIndex J) := lowerEdge b (midpoint b i.1)

def gridStop (b : ℝ) (i : GridIndex J) := upperEdge b (midpoint b i.1)

def gridWindow (b : ℝ) (i : GridIndex J) := Icc (gridStart b i) (gridStop b i)

def selectedOrbits (z : ↥J → OptionSpace ι) : Finset (GridIndex J) :=
  open Classical in
  Finset.univ.filter fun i => i.2 = true ∨ kind (z i.1).1 ≠ Sum.inl ()

def openOrbits (b : ℝ) (z : ↥J → OptionSpace ι) (t : ℝ) : Finset (GridIndex J) :=
  open Classical in (selectedOrbits z).filter fun i => t ∈ gridWindow b i

def gridLength (Q : ℝ) (d : ι → ℝ) (z : ↥J → OptionSpace ι) (j : ↥J) :=
  choiceLength Q d (kind (z j).1)

def gridPrimaryDir (z : ↥J → OptionSpace ι) (j : ↥J) : Dir :=
  value (0,0) (fun p _ => p.2) (z j).1

def gridDir (z : ↥J → OptionSpace ι) (i : GridIndex J) : Vec :=
  if i.2 then (z i.1).2.val else direction (gridPrimaryDir z i.1)

def gridBase (z : ↥J → OptionSpace ι) (i : GridIndex J) : Torus :=
  if i.2 then 0 else value 0 (fun _ y => y) (z i.1).1

def gridRadius (Q : ℝ) (d : ι → ℝ) (b : ℝ) (z : ↥J → OptionSpace ι)
    (i : GridIndex J) : ℝ :=
  if i.2 then b⁻¹ else primaryRadius amplitudeFactor (τ b) (gridLength Q d z i.1)

def gridAmplitude (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) : ℝ → ℝ :=
  if i.2 then cellAmp Q d (τ b) m e G i.1 (kind (z i.1).1)
  else waveAmplitude (gridLength Q d z i.1) (τ b) (midpoint b i.1)

/-- 理想路径在全窗起点的相对位移为零。 -/
def gridPath (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) : ℝ → Vec :=
  if i.2 then idealPath (gridStart b i) 0 (gridDir z i) (gridAmplitude Q d b m e G z i)
  else wavePath (gridLength Q d z i.1) (τ b) (midpoint b i.1) (gridPrimaryDir z i.1) 0

/-- 周期 D 的物理坐标，尚未叠加避碰平移和旧场漂移。 -/
def gridCenter (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) (t : ℝ) : Vec :=
  D • rep (gridBase z i) + gridPath Q d b m e G z i t

variable {i : GridIndex J}

theorem mem_selectedOrbits : i ∈ selectedOrbits z ↔
    i.2 = true ∨ kind (z i.1).1 ≠ Sum.inl () := by simp [selectedOrbits]

theorem mem_openOrbits : i ∈ openOrbits b z t ↔ i ∈ selectedOrbits z ∧ t ∈ gridWindow b i :=
  by simp only [openOrbits,Finset.mem_filter]

theorem gridEdge_order (hb : 0 < b) (i : GridIndex J) : gridStart b i ≤ gridStop b i :=
  edge_order hb _

theorem gridDir_norm (z : ↥J → OptionSpace ι) (i : GridIndex J) : ‖gridDir z i‖ = 1 := by
  unfold gridDir
  split
  · exact vector_norm _
  · exact direction_norm _

theorem gridCenter_wrapped (hD : 0 < D) :
    scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t) =
      gridBase z i + scaledWrap D⁻¹ (gridPath Q d b m e G z i t) := by
  rw [gridCenter,scaledWrap_add,scaledWrap,inv_smul_smul₀ hD.ne',wrap_rep]

theorem gridCenter_motion (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (D : ℝ) : IdealMotion (gridWindow b i) (gridAmplitude Q d b m e G z i) (gridDir z i)
      (gridCenter D Q d b m e G z i) := by
  have h : IdealMotion (gridWindow b i) (gridAmplitude Q d b m e G z i) (gridDir z i)
      (gridPath Q d b m e G z i) := by
    rcases i with ⟨j,_|_⟩
    · exact wave_motion _ _ _ _ _ _
    · exact idealPath_motion hA 0 _
  exact fun s hs => (h s hs).const_add _

theorem gridPath_initial (hb : 0 < b) (Q : ℝ) (d : ι → ℝ) (m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) :
    gridPath Q d b m e G z i (gridStart b i) = 0 := by
  rcases i with ⟨j,_|_⟩
  · exact wave_initial (τ_pos hb) (gridLength Q d z j) (midpoint b j) _ 0
      (by unfold gridStart lowerEdge; dsimp; linarith [τ_pos hb])
  · exact idealPath_initial _ _ _ _

theorem gridLength_pos (hd : ∀ k, 0 < d k) (Q : ℝ) {j : ↥J}
    (hi : (j,false) ∈ selectedOrbits z) : 0 < gridLength Q d z j := by
  have hn : kind (z j).1 ≠ Sum.inl () := (mem_selectedOrbits.mp hi).resolve_left (by simp)
  unfold gridLength
  cases h : kind (z j).1 with
  | inl a => exact (hn h).elim
  | inr k => exact travelLength_pos Q (hd k)

theorem gridRadius_pos (hb : 0 < b) (hd : ∀ k, 0 < d k) (Q : ℝ) (hi : i ∈ selectedOrbits z) :
    0 < gridRadius Q d b z i := by
  rcases i with ⟨j,_|_⟩
  · exact primaryRadius_pos amplitudeFactor_pos (gridLength_pos hd Q hi) (τ_pos hb)
  · exact inv_pos.mpr hb

theorem gridAmplitude_primary (hb : 0 < b) (j : ↥J) :
    gridAmplitude Q d b m e G z (j,false) (τ b * s) =
      primaryAmp (gridLength Q d z j) (τ b) (primaryWindow (s-j.val)) := by
  simp only [gridAmplitude,Bool.false_eq_true,ite_false,waveAmplitude,midpoint,← mul_sub,
    mul_div_cancel_left₀ _ (τ_pos hb).ne']

theorem gridAmplitude_compensation (hb : 0 < b) {γ : ℝ} (j : ↥J) :
    gridAmplitude Q d b (η b γ) e G z (j,true) (τ b * s) =
    compAmp orbitCount CV (τ b)
      (fillValue (η b γ) e G J (fun k => cellWeight Q d e k (selectedKind z k)) s)
      window s j := by
  have h := cellAmp_global hb z j.property Q d γ e G s
  rw [selectedKind_eq] at h
  exact h

theorem gridAmplitude_not_selected (hi : i ∉ selectedOrbits z) :
    gridAmplitude Q d b m e G z i = 0 := by
  have hn := mt mem_selectedOrbits.mpr hi
  push Not at hn
  funext t
  simp [gridAmplitude,hn.1,gridLength,hn.2,choiceLength,waveAmplitude,primaryAmp]

theorem gridWindow_iff (hb : 0 < b) :
    τ b * s ∈ gridWindow b i ↔ |s-i.1.val| ≤ 2/3 := by
  have ht := τ_pos hb
  rw [gridWindow,mem_Icc,gridStart,gridStop,lowerEdge,upperEdge,midpoint,abs_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor <;> apply (mul_le_mul_iff_right₀ ht).mp <;> linarith
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ ht.le,mul_le_mul_of_nonneg_left h₂ ht.le]

theorem gridAmplitude_outside (hb : 0 < b) (ht : t ≤ gridStart b i ∨ gridStop b i ≤ t) :
    gridAmplitude Q d b m e G z i t = 0 := by
  have ht' : 2 * τ b / 3 ≤ |t-midpoint b i.1| := by
    rw [le_abs]
    unfold gridStart gridStop lowerEdge upperEdge at ht
    rcases ht with h | h
    · right; linarith
    · left; linarith
  unfold gridAmplitude
  split
  · have ho : 2/3 ≤ |t / τ b - i.1.val| := by
      rw [show t / τ b - i.1.val = (t-τ b*i.1.val)/τ b by
        rw [sub_div,mul_div_cancel_left₀ _ (τ_pos hb).ne'],abs_div,abs_of_pos (τ_pos hb),
        le_div_iff₀ (τ_pos hb)]
      unfold midpoint at ht'
      linarith
    simp [cellAmp,localAmp,compAmp,window_off ho]
  · exact wave_zero (τ_pos hb) _ (by linarith [τ_pos hb])

theorem gridAmplitude_off (hb : 0 < b) (hi : i ∉ openOrbits b z t) :
    gridAmplitude Q d b m e G z i t = 0 := by
  by_cases hs : i ∈ selectedOrbits z
  · have h : t ∉ gridWindow b i := fun h => hi (mem_openOrbits.mpr ⟨hs,h⟩)
    apply gridAmplitude_outside hb
    simp only [gridWindow,mem_Icc,not_and_or,not_le] at h
    exact h.imp le_of_lt le_of_lt
  · rw [gridAmplitude_not_selected hs, Pi.zero_apply]

theorem gridAmplitude_lip (hb : 0 < b) (hd : ∀ k, 0 < d k) {C : ℝ}
    (hC : primaryPeak ≤ C)
    (hL : ∀ j : ↥J, LipschitzWith (C / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (i : GridIndex J) :
    LipschitzWith (C / τ b ^ 2).toNNReal (gridAmplitude Q d b m e G z i) := by
  unfold gridAmplitude
  split
  · exact hL _
  apply lipschitzWith_of_nnNorm_deriv_le ((wave_smooth _ _ _).differentiable (by simp))
  intro u
  have hl : gridLength Q d z i.1 ∈ Icc (0:ℝ) 1 := choiceLength_mem _ hd _
  have ht := τ_pos hb
  have hC' := primaryPeak_nonneg.trans hC
  rw [← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,Real.coe_toNNReal _ (by positivity),
    wave_deriv,abs_mul,abs_of_nonneg (div_nonneg hl.1 (sq_nonneg _)), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hl.2).trans
    ((primaryPeak_bound _).trans hC)) (sq_nonneg _)

theorem openOrbits_card (hb : 0 < b) (z : ↥J → OptionSpace ι) (t : ℝ) :
    (openOrbits b z t).card ≤ 4 := by
  refine (Finset.card_le_card_of_injOn (t := adjacent (t/τ b) ×ˢ (Finset.univ : Finset Bool))
    (fun i : GridIndex J => (i.1.val,i.2)) ?_ ?_).trans ?_
  · intro i hi
    have hw := (mem_openOrbits.mp hi).2
    rw [← mul_div_cancel₀ t (τ_pos hb).ne',gridWindow_iff hb] at hw
    exact Finset.mem_product.mpr ⟨mem_adjacent (by dsimp; linarith),Finset.mem_univ _⟩
  · intro i _ j _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd ℤ Bool) h)
  · simp [Finset.card_product,adjacent_card]

theorem gridAmplitude_nonneg (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (Q m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι) (i : GridIndex J) (t : ℝ) :
    0 ≤ gridAmplitude Q d b m e G z i t := by
  rcases i with ⟨j,_|_⟩
  · exact mul_nonneg (div_nonneg (choiceLength_mem Q hd _).1 (τ_pos hb).le) (window_nonneg _)
  · exact compAmp_nonneg orbitCount_pos CV_pos (τ_pos hb) (Real.sqrt_nonneg _)
      window_nonneg _ _

theorem gridAmplitude_deriv_primary (hb : 0 < b) (j : ↥J) :
    deriv (gridAmplitude Q d b m e G z (j,false)) (τ b * s) =
      gridLength Q d z j / τ b^2 * deriv primaryWindow (s-j.val) := by
  simp only [gridAmplitude,Bool.false_eq_true,ite_false,wave_deriv,midpoint,← mul_sub,
    mul_div_cancel_left₀ _ (τ_pos hb).ne']

end CriticalNS.Scheme
