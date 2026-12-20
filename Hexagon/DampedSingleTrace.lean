module

public import Hexagon.MovingTrace
public import Hexagon.DampedSingleGate
public import Hexagon.DampedMovingBand
public import Hexagon.GridWindowLayer
public import Hexagon.DampedSingleSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# 时间门与全时间正则性

原修正只定义在包含所有格窗的闭区间内。时间门在两端与外侧恒为零，
因而只需对其导数代表作零延拓。没有对各频带截断历史时间。
-/

@[expose] public section
noncomputable section
namespace Hexagon

open Hexagon.Fourier Hexagon.Positive Damped Chart MeasureTheory Set Pulse Scale Filter ChoiceSpace
open scoped ENNReal NNReal Real RealInnerProductSpace

variable {a b α β D q T : ℝ} {u X : Velocity} {E θ : ℝ → ℝ} {K : ℝ≥0}

namespace Damped

def timeProduct (θ : ℝ → ℝ) (u : Velocity) (t : ℝ) : Slice := θ t • u t

def timeProductSlope (θ : ℝ → ℝ) (u X : Velocity) (t : ℝ) : Slice :=
  θ t • X t + deriv θ t • u t

theorem TimeTrace.product (h : TimeTrace u X α β) (hK : LipschitzWith K θ) :
    TimeTrace (Damped.timeProduct θ u) (timeProductSlope θ u X) α β where
  smooth t ht := (h.smooth t ht).smul _
  slope := by
    filter_upwards [h.slope,ae_restrict_mem measurableSet_Icc] with t ht hm
    exact (ht.smul _).add ((h.smooth t hm).smul _)
  lip := by
    have hθ : TimeControl (Icc α β) (fun t (_ : Torus) => θ t) :=
      TimeControl.of_compact (fun _ _ => continuous_const) (fun _ => hK.lipschitzOnWith)
    have he (l : List Axis) : TimeControl (Icc α β)
        (fun t => partialsSlice l (Damped.timeProduct θ u t)) := by
      refine (hθ.smul (h.lip.control h.smooth l)).congr (fun t ht x => ?_)
      rw [Damped.timeProduct,partialsSlice_smul (h.smooth t ht),Pi.smul_apply]
    choose C _ hC using he
    intro k
    refine ⟨(words k).sup C,fun l hl x => ?_⟩
    exact (hC l x).weaken (Finset.le_sup (f := C) (mem_words.mpr hl))
  derivative := by
    filter_upwards [h.derivative,ae_restrict_of_ae hK.ae_differentiableAt_real] with t ht hd
    exact fun x => hd.hasDerivAt.smul (ht x)

theorem TimeTrace.product_global (h : TimeTrace u X α β) (hab : α ≤ β)
    (hK : LipschitzWith K θ) (hz : ∀ t ∉ Ioo α β, θ t = 0) :
    GlobalTrace (timeProduct θ u) (extendZero α β (timeProductSlope θ u X)) := by
  have h₀ (t) (ht : t ∉ Ioo α β) : Damped.timeProduct θ u t = 0 := by
    rw [Damped.timeProduct,hz t ht,zero_smul]
  have hg := (h.product hK).extend hab (h₀ α (by simp)) (h₀ β (by simp))
  have he : extendZero α β (Damped.timeProduct θ u) = Damped.timeProduct θ u := by
    funext t
    by_cases ht : t ∈ Icc α β
    · exact extendZero_on ht _
    exact (extendZero_off ht _).trans (h₀ _ (fun h' => ht (Ioo_subset_Icc_self h'))).symm
  rwa [he] at hg

variable {hD : 0 < D} {k : ℕ} {ρ P Q J : ℝ} {v : Velocity} {F G : ℝ → Residual}
    {V H Y : Bands D (wavelength D k) → Velocity}

theorem TimeCorrection.single_trace (h : TimeCorrection hD k b ρ P Q J α β v F G V H Y)
    (hH : ∀ w, BoundedPartialsOn (H w) α β)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (hab : α ≤ β)
    (hE : LipEnergy E) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β) :
    let θ := gateTime E b a q
    let z := totalVelocity D V
    let Z := totalVelocity D H
    let y := timeProduct θ z
    let y' := extendZero α β (timeProductSlope θ z Z)
    GlobalTrace y y' ∧
      (∀ t, energyTime E b a t ≤ 2*q → y t = 0) ∧
      (∀ t, (∫ x, y t x ∂dx) = 0) ∧ ∀ t, divergenceX (y t) = 0 := by
  intro θ z Z y y'
  have hz (t) (ht : t ∉ Ioo α β) : θ t = 0 :=
    (gateTime_off hq ((energyTime_external hb ha hT hwin ht).trans_le (by positivity))).1
  obtain ⟨K,hK⟩ := hE.2.2
  obtain ⟨K',hK'⟩ := gateTime_lipschitz hE.1 hK hb ha hq
  have hzero (t) (ht : t ∉ Icc α β) : y t = 0 := by
    change θ t • z t = 0
    rw [hz t (fun h' => ht (Ioo_subset_Icc_self h')),zero_smul]
  refine ⟨(h.trace_total hH).product_global hab hK' hz,?_,?_,?_⟩
  · intro t ht
    change gateTime E b a q t • z t = 0
    rw [(gateTime_off hq ht).1,zero_smul]
  · intro t
    by_cases ht : t ∈ Icc α β
    · change (∫ x, θ t • totalVelocity D V t x ∂dx) = 0
      rw [integral_smul,(h.total t ht).mean,smul_zero]
    rw [hzero t ht]
    simp
  · intro t
    by_cases ht : t ∈ Icc α β
    · change divergenceX (θ t • totalVelocity D V t) = 0
      rw [divergenceX_smul (h.total t ht).smooth,(h.total t ht).solenoidal]
      funext x
      simp
    rw [hzero t ht]
    simpa [leray_null] using divergenceX_leray (GlobalTrace.zero.smooth t)

end Damped

theorem Positive.SupportedOptions.single_quiet {k : ℕ} {d : Fin (k+1) → ℝ}
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    (hz : SupportedOptions (energyAt E b a) z) (hD : 0 < D) (hb : 0 < b) (ha : 0 < a)
    (hd : ∀ i, 0 < d i) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    (hg : ∀ s, gap (E s) a (energy u s)) {t : ℝ}
    (ht : energyTime E b a t ≤ 6 * η b γ₁) (Q : ℝ) :
    impulseSum (fun i : ↥(timeCells (T/spacing b a)) =>
      singleRaw D b Q (η b γ₁) d (energyAt E b a) (gapAt E u b a) i) z t = 0 :=
  singleImpulseSum_zero hD hb hd (hz.low_amplitude hb ha hd hT hη he hg ht Q)

end Hexagon
