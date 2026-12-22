module

public import CriticalNS.Correction.DampedShort
public import CriticalNS.Correction.DampedStrong
import Mathlib.Tactic.Abel

/-!
# 双时间热势和短原函数的原子相消

同一组选项用于每个频带。只检验每格的积分源与选中热初值相同，
在有限测试子空间外不要求两者相等。由此对每个偏导直接得到零初值
时间原函数，包括所有开启时刻的真实值。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory Filter
open scoped ENNReal

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ} {Y : ι → ℝ → Slice}
  {lo hi : ↥I → ℝ} {Z : ↥I → ℝ → Residual} {R : ι → ℝ}
  {A L r₀ d ν ℓ a b t : ℝ} {v : Velocity} {S : Finset Freq}

def bandSourceSum (hd : 0 < d) (hL : 0 < L) (Z : ↥I → ℝ → Residual) (t : ℝ) : Slice :=
  ∑ j : ↥I, bandPotential hd hL (Z j t)

def correctedPotential (hd : 0 < d) (hL : 0 < L) (r₀ : ℝ) (v : Velocity)
    (a b : ℝ) (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice)
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) (t : ℝ) : Slice :=
  prefixSolution L r₀ v a b I s ω Y t t + shortSum hd hL a b s h t

def correctedSlope (hd : 0 < d) (hL : 0 < L) (ν r₀ : ℝ) (v : Velocity)
    (a b : ℝ) (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice)
    (Z : ↥I → ℝ → Residual) (t : ℝ) : Slice :=
  prefixSlope ν L r₀ v a b I s ω Y t - bandSourceSum hd hL Z t

theorem smooth_correctedPotential (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) :
    SmoothSlice (correctedPotential hd hL r₀ v a b s ω Y h t) :=
  (smooth_prefixSolution hL h₀ hv ht hs hY ω).add (shortSum_smooth hd hL a b s h t)

theorem smooth_prefixSlope (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) : SmoothSlice (prefixSlope ν L r₀ v a b I s ω Y t) := by
  rw [prefixSlope,commutator_sub_transport hL h₀ hv ht hs hY]
  refine SmoothSlice.add (smoothSlice_sum _ fun j hj => ?_)
    (smooth_prefixSolution hL h₀ hv ht hs hY _)
  have hi := (Finset.mem_filter.mp hj).1
  exact (smooth_solutionSlope hL h₀ hv ht (hs j hi) (hY j hi) ν).smul _

theorem partialsSlice_shortSum (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (h : ∀ j : ↥I, BandSource (freqBall (ℓ/L) 2) (lo j) (hi j) A (Z j))
    (hjump : ∀ j : ↥I, bandPotential hd hL ((h j).integral a b) = Y j (s j))
    (ht : t ∈ Icc a b) (l : List Axis) (x : Torus) :
    partialsSlice l (shortSum hd hL a b s h t) x =
      (∑ j ∈ I.filter (fun j => s j ≤ t), partialsSlice l (Y j (s j)) x) -
      ∫ r in Ioc a t, ∑ j : ↥I, partialsSlice l (bandPotential hd hL (Z j r)) x := by
  rw [shortSum,partialsSlice_sum (fun j => (h j).short_smooth hd hL a b (s j) t),
    Finset.sum_apply,Finset.sum_filter,← Finset.sum_coe_sort I,
    integral_finsetSum _ (fun j _ => (h j).integrable_bandPotential hd hL hℓ hle l x a t),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h j).short_primitive hd hL hℓ hle ht, hjump j]

theorem finite_sources_ae (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) :
    ∀ᵐ t, ∀ j : ↥I, forceNorm (Z j t) ≠ ∞ :=
  ae_all_iff.mpr fun j => (h j).finite_ae

theorem correctedSlope_ae (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (ω : ι → ℝ → ℝ) (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j))
    (l : List Axis) (x : Torus) :
    (fun t => partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y t) x -
      ∑ j : ↥I, partialsSlice l (bandPotential hd hL (Z j t)) x)
      =ᵐ[volume.restrict (Icc a b)]
    (fun t => partialsSlice l (correctedSlope hd hL ν r₀ v a b s ω Y Z t) x) := by
  refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
  filter_upwards [finite_sources_ae h] with t hF ht
  have hf (j : ↥I) := smooth_bandPotential hd hL (hF j)
  have hp := smooth_prefixSlope hL h₀ hv ht hs (fun j hj => (hY j hj).smooth hd hL t) ω ν
  simp only [correctedSlope, bandSourceSum,
    partialsSlice_sub hp (smoothSlice_sum _ (fun j _ => hf j)), Pi.sub_apply,
    partialsSlice_sum hf, Finset.sum_apply]


theorem corrected_primitive (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (h₀ : 0 < r₀) (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (hw₀ : ∀ j ∈ I, ω j (s j) = 1)
    (h : ∀ j : ↥I, BandSource (freqBall (ℓ/L) 2) (lo j) (hi j) A (Z j))
    (hjump : ∀ j : ↥I, bandPotential hd hL ((h j).integral a b) = Y j (s j))
    (l : List Axis) (x : Torus) :
    TimePrimitive (fun t => partialsSlice l (correctedPotential hd hL r₀ v a b s ω Y h t) x)
      (fun t => partialsSlice l (correctedSlope hd hL ν r₀ v a b s ω Y Z t) x) a b := by
  let H (r : ℝ) := partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y r) x
  let K (r : ℝ) := ∑ j : ↥I, partialsSlice l (bandPotential hd hL (Z j r)) x
  have hH : IntegrableOn H (Icc a b) :=
    (prefix_distribution hd hL h₀ hv hs hY hw hw₀ l x).2.1
  have hK : IntegrableOn K (Icc a b) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact integrable_finsetSum _ fun j _ =>
      (h j).integrable_bandPotential hd hL hℓ hle l x a b
  have he := correctedSlope_ae hd hL h₀ hv hs hY ω h l x
  refine ⟨(hH.sub hK).congr he,fun t ht => ?_⟩
  have sub : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
  have hP := smooth_prefixSolution hL h₀ hv ht hs (fun j hj => (hY j hj).smooth hd hL t) ω
  rw [← integral_congr_ae (ae_mono (Measure.restrict_mono sub le_rfl) he),
    integral_sub (hH.mono_set sub) (hK.mono_set sub), correctedPotential,
    partialsSlice_add hP (shortSum_smooth hd hL a b s h t),Pi.add_apply,
    partialsSlice_shortSum hd hL hℓ hle h hjump ht,
    prefix_primitive hd hL h₀ hv hs hY hw hw₀ ht]
  abel

section Joint

variable {o q : ℤ} {B p c U : ℝ} {hc : c < 1/4} {w : Bands L ℓ} {s : ℤ → ℝ}
  {lo hi : ↥(Finset.Ico o q) → ℝ} {Z : ↥(Finset.Ico o q) → ℝ → Residual}
  {Y : ℤ → ℝ → Slice}

theorem JointBound.primitive (hy : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (h : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2) (lo j) (hi j) U (Z j))
    (hjump : ∀ j : ↥(Finset.Ico o q),
      bandPotential (wavelength_pos hL w) hL ((h j).integral a b) = Y j (s j))
    (T : Option ℝ) (l : List Axis) (x : Torus) :
    let hd := wavelength_pos hL w
    let r₀ := coarseRadius B (wavelength L w)
    TimePrimitive (fun t => partialsSlice l
      (correctedPotential hd hL r₀ v a b s (timeWeights T s) Y h t) x)
      (fun t => partialsSlice l
        (correctedSlope hd hL (√B)⁻¹ r₀ v a b s (timeWeights T s) Y Z t) x) a b := by
  have hd := wavelength_pos hL w
  exact corrected_primitive hd hL hℓ ((mem_retained hℓ).mp w.property)
    (hd.trans_le (coarseRadius_ge hB hd)) hv.continuous hs (R := fun _ => A * Scale.τ B)
    hy.1 (fun j _ => timeWeights_smooth T s j) (fun j _ => timeWeights_self T s j)
    h hjump l x

theorem selectedInput_jump {X : ↥(Finset.Ico o q) → Type} {G : ∀ j, X j → Residual}
    (hL : 0 < L) (hℓ : 0 < ℓ) (B : ℝ) (s : ℤ → ℝ) (k : ∀ j, X j)
    (h : ∀ j : ↥(Finset.Ico o q), BandSource (freqBall (ℓ/L) 2) (lo j) (hi j) U (Z j))
    (he : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2),
      (∫ r in Ioc a b, Z j r φ) = G j (k j) φ) (w : Bands L ℓ)
    (j : ↥(Finset.Ico o q)) :
    bandPotential (wavelength_pos hL w) hL ((h j).integral a b) =
      selectedInput (dyadicInput hL ℓ B s G) k w j (s j) := by
  rw [selectedInput_apply,dyadicInput,residualInput_self]
  refine bandPotential_eq _ _ hℓ ((mem_retained hℓ).mp w.property) fun φ hφ => ?_
  exact ((h j).integral_apply a b hφ).trans (he j φ hφ)

end Joint
end CriticalNS.Damped
