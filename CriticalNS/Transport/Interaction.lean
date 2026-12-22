module

public import CriticalNS.Transport.InteractionScale
public import CriticalNS.Foundation.TorusFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 在归一化体积及长度单位下估计两个分离脉冲的乘积及其一阶偏导。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open MeasureTheory Scale

variable {μ : Measure Torus} [IsFiniteMeasure μ] {f g : Torus → ℝ}
    {i : Axis} {x y : Torus} {a b d l F G M N : ℝ}

/-- μ 可取归一化区域的体积 l⁻³ dx。这里的速度分量还未乘物理速度单位 U。 -/
def mass (μ : Measure Torus) (f : Torus → ℝ) := ∫ x, |f x| ∂μ
def spatialD (l : ℝ) (i : Axis) (f : Torus → ℝ) : Torus → ℝ := fun x => l * partialX i f x

theorem integrable_abs (μ : Measure Torus) [IsFiniteMeasure μ] (hf : Continuous f) :
    Integrable (fun x => |f x|) μ :=
  hf.abs.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem spatialD_continuous (hf : SmoothScalar f) (l : ℝ) (i : Axis) :
    Continuous (spatialD l i f) :=
  continuous_const.mul (hf.partialX i).continuous

theorem mass_add_le (hf : Continuous f) (hg : Continuous g) (μ : Measure Torus)
    [IsFiniteMeasure μ] : mass μ (f+g) ≤ mass μ f + mass μ g := by
  rw [mass, mass, mass, ← integral_add (integrable_abs μ hf) (integrable_abs μ hg)]
  exact integral_mono (integrable_abs μ (hf.add hg))
    ((integrable_abs μ hf).add (integrable_abs μ hg)) (fun x => abs_add_le _ _)

theorem spatialD_mul (hf : SmoothScalar f) (hg : SmoothScalar g) (l : ℝ) (i : Axis) :
    spatialD l i (f*g) = spatialD l i f * g + f * spatialD l i g := by
  funext x
  change l * partialX i (fun y => f y * g y) x = l * partialX i f x * g x + f x * (l * partialX i g x)
  rw [Fourier.partialX_mul hf hg]
  ring

/-- 在每点至少有一个因子的远场界。先求导再应用这个判据。 -/
theorem mass_mul_le (hf : Continuous f) (hg : Continuous g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ t, |f t| ≤ a ∨ |g t| ≤ b) :
    mass μ (f*g) ≤ a * mass μ g + b * mass μ f := by
  have h₁ := (integrable_abs μ hg).const_mul a
  have h₂ := (integrable_abs μ hf).const_mul b
  rw [mass, mass, mass, ← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
  apply integral_mono (integrable_abs μ (hf.mul hg)) (h₁.add h₂)
  intro t
  simp only [Pi.mul_apply, abs_mul]
  rcases h t with h | h
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hb (abs_nonneg _)))
  · rw [mul_comm |f t|]
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg ha (abs_nonneg _)))

def FarBound (f : Torus → ℝ) (x : Torus) (l d a : ℝ) : Prop :=
  ∀ t, d/2 ≤ flatDist t x / l → |f t| ≤ a

theorem separated_mass (hf : Continuous f) (hg : Continuous g) (hl : 0 < l)
    (hxy : l*d ≤ flatDist x y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : FarBound f x l d a) (h₂ : FarBound g y l d b)
    (hM : mass μ f ≤ M) (hN : mass μ g ≤ N) :
    mass μ (f*g) ≤ a*N + b*M := by
  refine (mass_mul_le hf hg ha hb (fun t => ?_)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hN ha) (mul_le_mul_of_nonneg_left hM hb))
  rcases le_total (l*d/2) (flatDist t x) with h | h
  · exact Or.inl (h₁ t ((le_div_iff₀ hl).mpr (by linarith)))
  · exact Or.inr (h₂ t (far_of_separated hl hxy h))

theorem separated_derivative (hf : SmoothScalar f) (hg : SmoothScalar g) (hl : 0 < l)
    (hxy : l*d ≤ flatDist x y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : FarBound f x l d a) (h₂ : FarBound g y l d a)
    (h₃ : FarBound (spatialD l i f) x l d b) (h₄ : FarBound (spatialD l i g) y l d b)
    (hM : mass μ f ≤ M) (hN : mass μ g ≤ M)
    (hdM : mass μ (spatialD l i f) ≤ N) (hdN : mass μ (spatialD l i g) ≤ N) :
    mass μ (spatialD l i (f*g)) ≤ 2 * (b*M + a*N) := by
  have hdf := spatialD_continuous hf l i
  have hdg := spatialD_continuous hg l i
  have hleft := separated_mass hdf hg.continuous hl hxy hb ha h₃ h₂ hdM hN
  have hright := separated_mass hf.continuous hdg hl hxy ha hb h₁ h₄ hM hdN
  rw [spatialD_mul hf hg]
  exact (mass_add_le (hdf.mul hg.continuous) (hf.continuous.mul hdg) μ).trans
    ((add_le_add hleft hright).trans (le_of_eq (by ring)))

theorem pair_integral (hf : SmoothScalar f) (hg : SmoothScalar g) (hl : 0 < l)
    (hb : 0 < b) (hd : 0 < d) (hF : 0 ≤ F) (hG : 0 ≤ G) (hxy : l*d ≤ flatDist x y)
    (h₁ : FarBound f x l d (F * τ b / d^3)) (h₂ : FarBound g y l d (F * τ b / d^3))
    (h₃ : FarBound (spatialD l i f) x l d (G * τ b / d^4))
    (h₄ : FarBound (spatialD l i g) y l d (G * τ b / d^4))
    (hM : mass μ f ≤ M * τ b) (hM' : mass μ g ≤ M * τ b)
    (hN : mass μ (spatialD l i f) ≤ N * b^(-(1/2:ℝ)))
    (hN' : mass μ (spatialD l i g) ≤ N * b^(-(1/2:ℝ))) :
    mass μ (f*g) + mass μ (spatialD l i (f*g)) ≤
      pairScale b d (2*F*M) (2*G*M) (2*F*N) := by
  have ht := τ_pos hb
  have ha : 0 ≤ F * τ b / d^3 := by positivity
  have h₀ := separated_mass hf.continuous hg.continuous hl hxy ha ha h₁ h₂ hM hM'
  have h₁' := separated_derivative hf hg hl hxy ha (by positivity : 0 ≤ G * τ b / d^4)
    h₁ h₂ h₃ h₄ hM hM' hN hN'
  exact (add_le_add h₀ h₁').trans (le_of_eq (by unfold pairScale; ring))


/-- k 分别取 3 和 4 即给出速度与一阶导数的远场条件。 -/
theorem farBound_of_decay {r A H : ℝ} {k : ℕ}
    (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ A) (hc : 0 ≤ F)
    (hA : A * r^3 ≤ H)
    (h : ∀ t, |f t| ≤ A * (F * r^3 / (r + flatDist t x / l)^k)) :
    FarBound f x l d ((2:ℝ)^k * F * H / d^k) := by
  intro t ht
  have h₀ : 0 < d/2 := by positivity
  have h₁ := pow_le_pow_left₀ h₀.le (ht.trans
    (le_add_of_nonneg_left hr.le)) k
  refine (h t).trans ?_
  calc
    _ = F * (A*r^3) / (r + flatDist t x/l)^k := by ring
    _ ≤ F * (A*r^3) / (d/2)^k :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h₁
    _ ≤ F * H / (d/2)^k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hc) (by positivity)
    _ = _ := by rw [div_pow, div_div_eq_mul_div]; ring

theorem pair_integral_at_separation (hf : SmoothScalar f) (hg : SmoothScalar g) (hl : 0 < l)
    (hb : 1 ≤ b) (hF : 0 ≤ F) (hG : 0 ≤ G) (hM₀ : 0 ≤ M)
    (hxy : l * separation b ≤ flatDist x y)
    (h₁ : FarBound f x l (separation b) (F * τ b / separation b^3))
    (h₂ : FarBound g y l (separation b) (F * τ b / separation b^3))
    (h₃ : FarBound (spatialD l i f) x l (separation b) (G * τ b / separation b^4))
    (h₄ : FarBound (spatialD l i g) y l (separation b) (G * τ b / separation b^4))
    (hM : mass μ f ≤ M * τ b) (hM' : mass μ g ≤ M * τ b)
    (hN : mass μ (spatialD l i f) ≤ N * b^(-(1/2:ℝ)))
    (hN' : mass μ (spatialD l i g) ≤ N * b^(-(1/2:ℝ))) :
    mass μ (f*g) + mass μ (spatialD l i (f*g)) ≤
      (2*F*M + 2*G*M + 2*F*N) * b^(-(17/10:ℝ)) := by
  have hb' : 0 < b := by linarith
  exact (pair_integral hf hg hl hb' (separation_pos hb') hF hG hxy h₁ h₂ h₃ h₄
    hM hM' hN hN').trans (pairScale_le hb (by positivity) (by positivity))

/-- 对无分离的修正场，只使用逐点小量与脉冲的两个积分界。 -/
theorem bounded_partner (hf : SmoothScalar f) (hg : SmoothScalar g)
    (hval : ∀ t, |g t| ≤ F) (hder : ∀ t, |spatialD l i g t| ≤ G) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hM : mass μ f ≤ M) (hN : mass μ (spatialD l i f) ≤ N) :
    mass μ (f*g) + mass μ (spatialD l i (f*g)) ≤ F*M + F*N + G*M := by
  have hdf := spatialD_continuous hf l i
  have hdg := spatialD_continuous hg l i
  have aux {u v : Torus → ℝ} {P Q : ℝ} (hu : Continuous u) (hv : Continuous v)
      (hq : 0 ≤ Q) (h : ∀ t, |v t| ≤ Q) (hp : mass μ u ≤ P) :
      mass μ (u*v) ≤ Q*P := by
    have ht := mass_mul_le (μ := μ) hu hv (le_refl (0:ℝ)) hq (fun t => Or.inr (h t))
    rw [zero_mul, zero_add] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hp hq)
  have hv := aux hf.continuous hg.continuous hF hval hM
  have hd := aux hdf hg.continuous hF hval hN
  have hc := aux hf.continuous hdg hG hder hM
  rw [spatialD_mul hf hg, add_assoc]
  exact add_le_add hv ((mass_add_le (hdf.mul hg.continuous) (hf.continuous.mul hdg) μ).trans
    (add_le_add hd hc))


end CriticalNS.Pulse
