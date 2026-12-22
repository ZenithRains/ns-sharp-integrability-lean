module

public import CriticalNS.Iteration.GridLaplace
public import CriticalNS.Scales.PriorScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 跨步保留的脉冲数据。每代只保存实际选项、振幅输入、核与中心。后续使用的能量、面积与速度上界从这些数据恢复。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {Q b l t : ℝ}

structure SavedWave where
  cells : Finset ℤ
  k : ℕ
  d : Fin (k+1) → ℝ
  z : ↥cells → OptionSpace (Fin (k+1))
  m₀ : ℝ
  e : ℝ → ℝ
  G : ℝ → ℝ
  K : Hill.Kernel
  path : GridIndex cells → ℝ → Vec

namespace SavedWave

def reps (w : SavedWave) := selectedOrbits w.z

def radius (w : SavedWave) (Q b : ℝ) := gridRadius Q w.d b w.z

def amp (w : SavedWave) (Q b : ℝ) := gridAmplitude Q w.d b w.m₀ w.e w.G w.z

def wave (w : SavedWave) (Q b l : ℝ) :=
  gridWave l Q w.d b w.m₀ w.e w.G w.z w.K w.path

structure Valid (w : SavedWave) (Q b l : ℝ) : Prop where
  bands : ∀ i, 0 < w.d i
  gate : 0 < w.m₀
  gap : ∀ s, w.G s ≤ 10
  kernel : w.K.rOut ≤ 1
  rotation : ∀ g y, w.K.normed volume (rotate g y) = w.K.normed volume y
  small : ∀ i ∈ w.reps, l * w.radius Q b i ≤ 1/100
  continuous : ∀ i ∈ w.reps, Continuous (w.amp Q b i)
  speed : ∀ i ∈ w.reps,
    LipschitzOnWith ((gridHeight Q + 1) / τ b).toNNReal (w.path i) (gridWindow b i)

variable {w : SavedWave} {i : GridIndex w.cells}

theorem Valid.radius_pos (h : w.Valid Q b l) (hb : 0 < b) (hi : i ∈ w.reps) :
    0 < w.radius Q b i := gridRadius_pos hb h.bands Q hi

theorem Valid.lower (h : w.Valid Q b l) (hb : 0 < b) (hi : i ∈ w.reps) :
    gridRadiusLower Q ≤ b * w.radius Q b i :=
  gridRadius_lower hb h.bands hi

theorem Valid.energy (h : w.Valid Q b l) (hb : 0 < b) (hi : i ∈ w.reps) (s : ℝ) :
    w.amp Q b i s ^ 2 * w.radius Q b i ^ 3 ≤ gridEnergy Q :=
  gridAmplitude_energy hb h.bands h.gate h.gap hi

theorem Valid.support (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (hi : i ∈ w.reps) :
    l * w.radius Q b i * w.K.rOut < 1/2 := by
  nlinarith [mul_pos hl (h.radius_pos hb hi),h.small i hi,h.kernel]

theorem Valid.representative (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l)
    (hi : i ∈ w.reps) (s : ℝ) :
    Equivariant (pulseOrbit (periodVelocity (l*w.radius Q b i) w.K)
      (gridDir w.z i) (scaledWrap l (w.path i s)) (w.amp Q b i s)) :=
  pulseOrbit_equivariant (fun g => periodVelocity_push g (mul_pos hl (h.radius_pos hb hi))
    (h.support hb hl hi) (h.rotation g) _) _ _

theorem valid_of_motion {V : Velocity} (hb : 0 < b)
    (hd : ∀ k, 0 < w.d k) (hm : 0 < w.m₀) (hG : ∀ s, w.G s ≤ 10) (hK : w.K.rOut ≤ 1)
    (hrot : ∀ g y, w.K.normed volume (rotate g y) = w.K.normed volume y)
    (hs : ∀ i ∈ w.reps, l*w.radius Q b i ≤ 1/100)
    (hA : ∀ i ∈ w.reps, Continuous (w.amp Q b i))
    (hX : ∀ i ∈ w.reps, CenterMotion l (gridWindow b i) V
      (w.amp Q b i) (gridDir w.z i) (w.path i))
    (hV : ∀ t x, ‖V t x‖ ≤ b^(3/2:ℝ)) :
    w.Valid Q b l := by
  refine ⟨hd,hm,hG,hK,hrot,hs,hA,fun i hi => ?_⟩
  have he : (gridHeight Q+1)/τ b = gridHeight Q*b^(3/2:ℝ)+b^(3/2:ℝ) := by
    rw [τ_rpow hb, Real.rpow_neg hb.le,div_inv_eq_mul,add_mul,one_mul]
  rw [he]
  exact gridCenter_lip hb hd hm hG (hX i hi) (fun t _ => hV t _)

end SavedWave


end CriticalNS.Scheme
