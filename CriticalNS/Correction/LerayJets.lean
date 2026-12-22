module

public import CriticalNS.Correction.LerayGradient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 由各有序方向的两级输入估计得到投影后的单项估计。
先保留每个频带的最小值，最后才选择分割尺度。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory Damped Chart
open scoped Real

variable {D U V : ℝ} {v : Slice}

theorem norm_spatialGradient_le_columns (D : ℝ) (v : Slice) (x : Torus)
    (h : ∀ i, ‖physicalDiff D i v x‖ ≤ V) :
    ‖spatialGradient D v x‖ ≤ √3 * V := by
  have hv := (norm_nonneg _).trans (h 0)
  rw [← Real.sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2))).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hv,Nat.cast_ofNat]

theorem norm_physicalCurl_le_columns (D : ℝ) (v : Slice) (x : Torus)
    (h : ∀ i, ‖physicalDiff D i v x‖ ≤ V) :
    ‖physicalCurl D v x‖ ≤ √6 * V := by
  refine (norm_physicalCurl_gradient D v x).trans
    ((mul_le_mul_of_nonneg_left (norm_spatialGradient_le_columns D v x h)
      (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← mul_assoc,← Real.sqrt_mul (by positivity)]
  norm_num

theorem directionalMass_le_columns (D : ℝ) (v : Slice) (h : ∀ i, physicalL1 D (physicalDiff D i v) ≤ V) :
    directionalMass D v ≤ 3 * V := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]

theorem leray_jet_point (hD : 0 < D) (hv : SmoothSlice v) (l : List Axis)
    (hu : ∀ x, ‖physicalPartial D l v x‖ ≤ U)
    (hw : ∀ i x, ‖physicalPartial D (i::l) v x‖ ≤ V) (x : Torus) :
    ‖physicalPartial D l (leray v) x‖ ≤ lerayPrice D U (√6 * V) := by
  rw [physicalPartial_leray D hv]
  have hs : SmoothSlice (physicalPartial D l v) := (smooth_partialsSlice hv l).smul _
  apply leray_point hD hs hu
  exact fun y => norm_physicalCurl_le_columns D _ y fun i => by
    rw [physicalDiff_partial hv]
    exact hw i y

theorem leray_jet_mass (hD : 0 < D) (hv : SmoothSlice v) (l : List Axis)
    (hu : physicalL1 D (physicalPartial D l v) ≤ U)
    (hw : ∀ i, physicalL1 D (physicalPartial D (i::l) v) ≤ V) :
    physicalL1 D (physicalPartial D l (leray v)) ≤ lerayPrice D U (3 * V) := by
  rw [physicalPartial_leray D hv]
  have hs : SmoothSlice (physicalPartial D l v) := (smooth_partialsSlice hv l).smul _
  apply leray_mass_of_bounds hD hs hu
  refine (mass_physicalCurl_directional hD hs).trans (directionalMass_le_columns D _ fun i => ?_)
  rw [physicalDiff_partial hv]
  exact hw i

theorem laplace_leray_jet_mass (hD : 0 < D) (hv : SmoothSlice v)
    (hw : ∀ i j, physicalL1 D (physicalPartial D [i,j] v) ≤ V) :
    physicalL1 D (physicalLaplace D (leray v)) ≤ 9 * V := by
  refine (laplace_leray_partial hD hv).trans
    ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hw i j).trans_eq ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
  ring

def lerayJetLog (D h c : ℝ) :=
  (1 + Real.log (D/h)/Real.log 2) * lerayBandCost + 2 * c * curlBandCost

theorem lerayJetLog_nonneg {h c : ℝ} (hh : 0 < h) (hhD : h ≤ D) (hc : 0 ≤ c) :
    0 ≤ lerayJetLog D h c := by
  have hA := lerayBandCost_nonneg
  have hB := curlBandCost_nonneg
  have hL := Real.log_nonneg ((one_le_div hh).mpr hhD)
  unfold lerayJetLog
  positivity

theorem lerayPrice_le_jetLog {h c : ℝ} (hh : 0 < h) (hhD : h ≤ D) (hc : 0 ≤ c)
    (hU : 0 ≤ U) (k : ℕ) :
    lerayPrice D (U / h^k) (c * (U / h^(k+1))) ≤ lerayJetLog D h c * U / h^k := by
  refine (lerayPrice_le_log hh hhD (by positivity) (by positivity)).trans_eq ?_
  rw [lerayLog,lerayJetLog,pow_succ]
  field_simp

end CriticalNS.Fourier
