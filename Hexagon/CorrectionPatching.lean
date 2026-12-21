module

public import Hexagon.FiniteCorrection
public import Hexagon.GlobalTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
命题 3.4 中时间修正的窗口相容性。长项只依赖格点与终点之间的流，
短项只依赖扩展单元中的有限频谱数据。改变环境窗口不改变选项或价格。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive Chart MeasureTheory Filter Set
open scoped Real ENNReal RealInnerProductSpace

variable {o q : ℤ} {L ℓ d B A a b a' b' α β t u p c : ℝ}
  {s : ℤ → ℝ} {v : Velocity} {S : Finset Freq} {F : ℝ → Residual}
  {Z : ↥(Finset.Ico o q) → ℝ → Residual}
  {Y : Bands L ℓ → ℤ → ℝ → Slice} {hc : c < 1/4}

theorem JointBound.window {w : Bands L ℓ} {W : ℤ → ℝ → Slice}
    (h : JointBound o q L ℓ B A p hc v a b s w W)
    (hB : 1 ≤ B) (hL : 0 < L) (hv : TransportOn v a b) (hv' : TransportOn v a' b')
    (hs : ∀ i ∈ Finset.Ico o q, s i ∈ Icc a b)
    (hs' : ∀ i ∈ Finset.Ico o q, s i ∈ Icc a' b') :
    JointBound o q L ℓ B A p hc v a' b' s w W := by
  have hd := wavelength_pos hL w
  exact ⟨h.1,h.2.1.window hL (hd.trans_le (coarseRadius_ge hB hd))
    hv.continuous hv'.continuous (Finset.Subset.refl _) hs hs',h.2.2⟩

theorem BandSource.integral_same_on_support (h : BandSource S α β A F)
    (he : ∀ r ∈ Ioc α β, r ∈ Ioc a b ↔ r ∈ Ioc a' b')
    (φ : SpatialTest) (hφ : φ ∈ bandTests S) :
    h.integral a b φ = h.integral a' b' φ := by
  have hz : (fun r => F r φ) =ᵐ[volume] (Ioc α β).indicator (fun r => F r φ) := by
    filter_upwards [h.supported] with r hr
    by_cases hu : r ∈ Ioc α β
    · rw [indicator_of_mem hu]
    rw [indicator_of_notMem hu, hr hu]
    rfl
  have ha : Ioc a b ∩ Ioc α β = Ioc a' b' ∩ Ioc α β := by
    ext r
    exact ⟨fun h => ⟨(he r h.2).mp h.1,h.2⟩, fun h => ⟨(he r h.2).mpr h.1,h.2⟩⟩
  rw [h.integral_apply _ _ hφ,h.integral_apply _ _ hφ,
    integral_congr_ae (ae_restrict_of_ae hz), integral_congr_ae (ae_restrict_of_ae hz),
    setIntegral_indicator measurableSet_Ioc,setIntegral_indicator measurableSet_Ioc,ha]

theorem BandSource.short_window (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (hw : Ioc α β ⊆ Ioc a b) (hw' : Ioc α β ⊆ Ioc a' b') (u t : ℝ) :
    h.short hd hL a b u t = h.short hd hL a' b' u t := by
  unfold short
  split
  · exact bandPotential_eq hd hL hℓ hle
      (h.integral_same_on_support fun _ hr =>
        ⟨fun h => ⟨h.1,(hw' hr).2⟩,fun h => ⟨h.1,(hw hr).2⟩⟩)
  · exact congrArg Neg.neg (bandPotential_eq hd hL hℓ hle
      (h.integral_same_on_support fun _ hr =>
        ⟨fun h => ⟨(hw' hr).1,h.2⟩,fun h => ⟨(hw hr).1,h.2⟩⟩))

theorem applied_window (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hv : TransportOn v a b) (hv' : TransportOn v a' b')
    (hs : ∀ i ∈ Finset.Ico o q, s i ∈ Icc a b)
    (hs' : ∀ i ∈ Finset.Ico o q, s i ∈ Icc a' b')
    (hw : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a b)
    (hw' : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a' b')
    (ht : t ∈ Icc a b) (ht' : t ∈ Icc a' b') (Y : Bands L ℓ → ℤ → ℝ → Slice)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) A (Z j))
    (T : Bands L ℓ → Option ℝ) (w : Bands L ℓ) :
    appliedPotential hL v a b s Y hZ T w t = appliedPotential hL v a' b' s Y hZ T w t ∧
    appliedSlope hL B v a b s Y Z T w t = appliedSlope hL B v a' b' s Y Z T w t ∧
    appliedError hL v a b s Y hZ T w t = appliedError hL v a' b' s Y hZ T w t := by
  have hd := wavelength_pos hL w
  have hle := (mem_retained hℓ).mp w.property
  let r := radii L ℓ B w
  have hr : 0 < r := hd.trans_le (coarseRadius_ge hB hd)
  let I := Finset.Ico o q
  have hu (i) (hi : i ∈ I) :=
    solution_window hL hr hv.continuous hv'.continuous (hs i hi) ht (hs' i hi) ht'
  have hP (ω : ℤ → ℝ → ℝ) : prefixSolution L r v a b I s ω (Y w) t t =
      prefixSolution L r v a' b' I s ω (Y w) t t := by
    unfold prefixSolution
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i hi => ?_)
    rw [hu i (Finset.mem_filter.mp hi).1]
  have hC (ν : ℝ) (ω : ℤ → ℝ → ℝ) : commutatorError ν L r v a b I s ω (Y w) t =
      commutatorError ν L r v a' b' I s ω (Y w) t := by
    unfold commutatorError
    refine congrArg (ν • ·) (Finset.sum_congr rfl fun i hi => ?_)
    simp only [solutionCommutator,hu i (Finset.mem_filter.mp hi).1]
  have hS : shortSum hd hL a b s hZ t = shortSum hd hL a' b' s hZ t :=
    Finset.sum_congr rfl fun j _ => (hZ j).short_window hd hL hℓ hle (hw j) (hw' j) (s j) t
  unfold r at hP hC
  unfold I at hP hC
  simp only [appliedPotential,appliedSlope,appliedError,correctedPotential,correctedSlope,
    potentialError,prefixSlope,cutoffError,hP,hS,hC,and_self]

section Traces

variable {n : ℕ} {hL : 0 < L} {P Q K ρ ν r : ℝ} {U W E U' W' E' J : Velocity}
  {M : ℝ → Residual}

theorem BandEvolution.congr (h : BandEvolution L ν r a b v U W E J)
    (hU : EqOn U U' (Icc a b)) (hW : EqOn W W' (Icc a b)) (hE : EqOn E E' (Icc a b)) :
    BandEvolution L ν r a b v U' W' E' J := by
  have hm := ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc
  refine ⟨fun t ht => (hU ht) ▸ h.smooth t ht,
    (hm.and h.slope).mono fun t ht => (hW ht.1) ▸ ht.2,
    fun t ht => (hE ht) ▸ h.error t ht,fun l x => ?_,?_⟩
  · exact (h.primitive l x).congr (fun t ht => congrArg (fun z => partialsSlice l z x) (hU ht))
      (hm.mono fun t ht => congrArg (fun z => partialsSlice l z x) (hW ht))
  filter_upwards [hm,h.equation] with t ht he
  simpa only [hU ht,hW ht,hE ht] using he

theorem BoundedPartialsOn.congr (h : BoundedPartialsOn W a b) (he : EqOn W W' (Icc a b)) :
    BoundedPartialsOn W' a b := by
  intro l
  obtain ⟨C,hC⟩ := h l
  refine ⟨C,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,hC] with t ht hc
  rw [← he ht]
  exact hc

theorem TimeTrace.mono (h : TimeTrace U W a b) (hs : Icc a' b' ⊆ Icc a b) :
    TimeTrace U W a' b' := by
  have hμ := Measure.restrict_mono (μ := (volume : Measure ℝ)) hs le_rfl
  refine ⟨fun t ht => h.smooth t (hs ht),ae_mono hμ h.slope,?_,ae_mono hμ h.derivative⟩
  intro k
  obtain ⟨C,hC⟩ := h.lip k
  exact ⟨C,fun l hl x => (hC l hl x).mono hs⟩

variable {V X R V' X' R' : Bands L (wavelength L n) → Velocity}

theorem TimeCorrection.congr (h : TimeCorrection hL n B ρ P Q K a b v F M V X R)
    (hV : ∀ w, EqOn (V w) (V' w) (Icc a b))
    (hX : ∀ w, EqOn (X w) (X' w) (Icc a b))
    (hR : ∀ w, EqOn (R w) (R' w) (Icc a b)) :
    TimeCorrection hL n B ρ P Q K a b v F M V' X' R' := by
  have hz (t) (ht : t ∈ Icc a b) : totalVelocity L V t = totalVelocity L V' t :=
    Finset.sum_congr rfl fun w _ => by rw [hV w ht]
  have hx (t) (ht : t ∈ Icc a b) : totalVelocity L X t = totalVelocity L X' t :=
    Finset.sum_congr rfl fun w _ => by rw [hX w ht]
  have hr (t) (ht : t ∈ Icc a b) :
      totalStress L (radii L (wavelength L n) B) v V R t =
        totalStress L (radii L (wavelength L n) B) v V' R' t := by
    simp only [totalStress,hz t ht,fun w => hV w ht,fun w => hR w ht]
  refine ⟨fun w => (h.evolution w).congr (hV w) (hX w) (hR w),?_,?_,?_,?_⟩
  · intro t ht
    refine ⟨fun w => ?_,fun w => ?_,fun w => ?_⟩
    · rw [← hV w ht]
      exact (h.bands t ht).potential w
    · rw [← hR w ht]
      exact (h.bands t ht).smooth w
    · rw [← hR w ht]
      exact (h.bands t ht).error w
  · intro t ht
    rw [← hz t ht,← hr t ht]
    exact h.total t ht
  · intro l x
    refine (h.primitive l x).congr (fun t ht => congrArg (fun z => partialsSlice l z x) (hz t ht)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact congrArg (fun z => partialsSlice l z x) (hx t ht)
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.equation] with t ht he
  simpa only [hz t ht,hx t ht,hr t ht] using he

/-- 对任意包住固定网格的时间窗口都成立，并使用同一组定义于全轴的场。 -/
def WholeCorrection (hL : 0 < L) (n : ℕ) (B ρ P Q K a b : ℝ)
    (v : Velocity) (F M : ℝ → Residual) (V X R : Bands L (wavelength L n) → Velocity) :=
  ∀ α β, α ≤ a → b ≤ β →
    TimeCorrection hL n B ρ P Q K α β v F M V X R ∧ (∀ w, BoundedPartialsOn (X w) α β)

theorem WholeCorrection.trace (h : WholeCorrection hL n B ρ P Q K a b v F M V X R) :
    GlobalTrace (totalVelocity L V) (totalVelocity L X) ∧
      ∀ w, GlobalTrace (fun t => physicalCurl L (V w t)) (fun t => physicalCurl L (X w t)) := by
  constructor
  · intro α β _
    obtain ⟨hc,hb⟩ := h (min a α) (max b β) (min_le_left _ _) (le_max_left _ _)
    exact (hc.trace_total hb).mono (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
  intro w α β _
  obtain ⟨hc,hb⟩ := h (min a α) (max b β) (min_le_left _ _) (le_max_left _ _)
  exact (hc.trace_band hb w).mono (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))

theorem WholeCorrection.total (h : WholeCorrection hL n B ρ P Q K a b v F M V X R) (t : ℝ) :
    TotalBounds L (wavelength L n) B ρ P Q K (v t) (totalVelocity L V t)
      (totalStress L (radii L (wavelength L n) B) v V R t) :=
  (h (min a t) (max b t) (min_le_left _ _) (le_max_left _ _)).1.total t
    ⟨min_le_right _ _,le_max_right _ _⟩

def WholeCorrection.residual (h : WholeCorrection hL n B ρ P Q K a b v F M V X R) (t : ℝ) :=
  stressResidual L (h.total t).stress.smooth

theorem WholeCorrection.zeq (h : WholeCorrection hL n B ρ P Q K a b v F M V X R) :
    let hℓ := div_pos (wavelength_pos hL n) hL
    ∀ᵐ t, ∀ φ : SpatialTest,
      boxPair L φ (rawMomentum L (√B)⁻¹ (v t) (totalVelocity L V t) (totalVelocity L X t)) =
        -lowResidual hℓ (F t) φ - lowResidual hℓ (M t) φ + h.residual t φ := by
  refine ae_from_intervals fun α β _ => ?_
  obtain ⟨hc,_⟩ := h (min a α) (max b β) (min_le_left _ _) (le_max_left _ _)
  have hs := Icc_subset_Icc (min_le_right a α) (le_max_right b β)
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hc.equation] with t ht
  exact ht.choose_spec

theorem WholeCorrection.zall (h : WholeCorrection hL n B ρ P Q K a b v F M V X R)
    (w : Bands L (wavelength L n)) (t : ℝ) :
    let d := wavelength L w
    PotentialBounds L d B P Q (V w t) ∧ VelocityBounds L d B P Q (physicalCurl L (V w t)) :=
  (h (min a t) (max b t) (min_le_left _ _) (le_max_left _ _)).1.zall w
    ⟨min_le_right _ _,le_max_right _ _⟩

theorem WholeCorrection.zerr (h : WholeCorrection hL n B ρ P Q K a b v F M V X R)
    (t : ℝ) :
    let z := totalVelocity L V
    forceNorm (h.residual t) + stressNorm L (h.residual t) +
      ENNReal.ofReal |∫ x, ⟪v t x,z t x⟫ ∂boxVolume L⁻¹| + ENNReal.ofReal (physicalEnergy L (z t)) ≤
      ENNReal.ofReal (totalErrorPrice L (wavelength L n) B ρ P Q K) :=
  (h.total t).zerr hL

theorem WholeCorrection.zder (h : WholeCorrection hL n B ρ P Q K a b v F M V X R)
    (hℓ : wavelength L n ≤ 1) (hB : 0 < B) (hP : 0 ≤ P) (t : ℝ) :
    let z := totalVelocity L V t
    (∀ x y, ‖z x‖ + ‖spatialGradient L z y‖ ≤
      (8/7+16/15) * P * Scale.τ B * ((wavelength L n)^4)⁻¹) ∧
    (∫ x, ‖spatialGradient L z x‖ ∂boxVolume L⁻¹) + physicalL1 L (physicalLaplace L z) ≤
      (n+1 : ℝ) * (Q * √B) :=
  (h (min a t) (max b t) (min_le_left _ _) (le_max_left _ _)).1.zder hℓ hB hP
    ⟨min_le_right _ _,le_max_right _ _⟩

theorem WholeCorrection.trace_potential (h : WholeCorrection hL n B ρ P Q K a b v F M V X R)
    (w : Bands L (wavelength L n)) : GlobalTrace (V w) (X w) := by
  intro α β _
  obtain ⟨hc,hb⟩ := h (min a α) (max b β) (min_le_left _ _) (le_max_left _ _)
  have he := hc.evolution w
  have ht : TimeTrace (V w) (X w) (min a α) (max b β) :=
    ⟨he.smooth,he.slope,((hc.regularity hb).1 w).1,
      (simultaneous_time_derivative he.smooth he.slope he.primitive (hb w)).mono
        fun _ hu => hu.value⟩
  exact ht.mono (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))

end Traces

/-- 逐时取包住全部格点及 t 的窗口。相容性使该定义与窗口大小无关。 -/
def patch {ι : Type} (a b : ℝ) (V : ℝ → ℝ → ι → Velocity) (w : ι) (t : ℝ) : Slice :=
  V (min a t) (max b t) w t

def WholeAppliedCorrection {U : ℝ} (hL : 0 < L) (n : ℕ) (A p : ℝ) (hc : c < 1/4)
    (v : Velocity) (a b : ℝ) (F M : ℝ → Residual) (s : ℤ → ℝ)
    (Y : Bands L (wavelength L n) → ℤ → ℝ → Slice)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (wavelength L n/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (T : Bands L (wavelength L n) → Option ℝ) (T₀ : Option ℝ) (K J ρ : ℝ) : Prop :=
  let D := selectionP (Finset.Ico o q).card B L (wavelength L n)
  let P := potentialTop D A p hc T₀ U
  let Q := potentialOne B Scale.γ₂ A hc U
  let H := errorConstant U K J (longConstant B D A p hc T₀ ρ)
  WholeCorrection hL n B ρ P Q H a b v F M
    (patch a b fun x y => appliedPotential hL v x y s Y hZ T)
    (patch a b fun x y => appliedSlope hL B v x y s Y Z T)
    (patch a b fun x y => appliedError hL v x y s Y hZ T)

theorem wholeApplied_of_windows {n : ℕ} {U K J ρ : ℝ} {M : ℝ → Residual}
    {T : Bands L (wavelength L n) → Option ℝ} {T₀ : Option ℝ}
    {Y : Bands L (wavelength L n) → ℤ → ℝ → Slice}
    (hL : 0 < L) (hB : 1 ≤ B) (hv : ∀ α β, TransportOn v α β)
    (hs : ∀ i ∈ Finset.Ico o q, s i ∈ Icc a b)
    (hw : ∀ j : ↥(Finset.Ico o q), Ioc (lowerEdge B (s j)) (upperEdge B (s j)) ⊆ Ioc a b)
    (hZ : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (wavelength L n/L) 2)
      (lowerEdge B (s j)) (upperEdge B (s j)) U (Z j))
    (hY : ∀ w, JointBound o q L (wavelength L n) B A p hc v a b s w (Y w))
    (h : ∀ α β, α ≤ a → b ≤ β → AppliedCorrection hL n A p hc v α β F M s Y hZ T T₀ K J ρ) :
    WholeAppliedCorrection hL n A p hc v a b F M s Y hZ T T₀ K J ρ := by
  intro α β ha hb
  have hs' (i) (hi : i ∈ Finset.Ico o q) := Icc_subset_Icc ha hb (hs i hi)
  have hw' (i) := (hw i).trans (Ioc_subset_Ioc ha hb)
  have he (w : Bands L (wavelength L n)) (t : ℝ) (ht : t ∈ Icc α β) :=
    applied_window hB hL (wavelength_pos hL n) (hv α β) (hv (min a t) (max b t))
      hs' (fun i hi => Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hs i hi))
      hw' (fun i => (hw i).trans (Ioc_subset_Ioc (min_le_left _ _) (le_max_left _ _)))
      ht ⟨min_le_right _ _,le_max_right _ _⟩ Y hZ T w
  constructor
  · exact TimeCorrection.congr (h α β ha hb) (fun w t ht => (he w t ht).1)
      (fun w t ht => (he w t ht).2.1) (fun w t ht => (he w t ht).2.2)
  intro w
  have hn (j) := (hY j).window hB hL (hv a b) (hv α β) hs hs'
  exact (appliedSlope_bounded (hv α β) hL hB hs' hZ hn T w).congr
    (fun t ht => (he w t ht).2.1)

end Hexagon.Damped
