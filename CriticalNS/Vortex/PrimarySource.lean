module

public import CriticalNS.Vortex.PrimaryOptions
public import CriticalNS.Vortex.StressAction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 主脉冲作为投影分布。每个选项按同一物理负梯度与冲量张量配对。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse ChoiceSpace
open scoped RealInnerProductSpace

variable {ι : Type*} {D γ ℓ τ Q : ℝ} {d : ι → ℝ}

theorem impulse_path (D γ ℓ τ : ℝ) (e : Dir) (i j : Axis)
    {f : Torus → ℝ} (hf : Continuous f) (y : Torus) :
    impulse D γ ℓ τ e i j f y =
      2*π*γ*ℓ*τ * dyad e i j * c₂ * ∫ z, f (y + z) ∂pathLaw D ℓ e := by
  have he : (∫ z, f (y + z) ∂pathLaw D ℓ e) =
      c₂⁻¹ * ∫ s, primarySq s * f (y + shift D ℓ e s) :=
    integral_densityLaw (shift_continuous D ℓ e).measurable primarySq_measurable primarySq_nonneg
      c₂_pos (f := fun z => f (y+z)) (hf.comp (continuous_const.add continuous_id)).stronglyMeasurable
  rw [impulse,he,mul_assoc _ c₂,mul_inv_cancel_left₀ c₂_pos.ne']

def componentImpulse (D γ ℓ τ : ℝ) (e : Dir) (i j : Axis) (y : Torus) : Residual where
  toFun φ := impulse D γ ℓ τ e i j (stressEntry D φ i j) y
  map_add' := by
    intro φ ψ
    have hi (u : SpatialTest) : Integrable (fun z => stressEntry D u i j (y+z)) (pathLaw D ℓ e) :=
      ((stressEntry_smooth D u i j).continuous.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [impulse_path _ _ _ _ _ _ _ (stressEntry_smooth _ _ _ _).continuous,
      stressEntry_eq, map_add, ContinuousMap.add_apply, PiLp.add_apply]
    rw [integral_add, mul_add]
    · simp_rw [← stressEntry_eq]; exact hi φ
    · simp_rw [← stressEntry_eq]; exact hi ψ
  map_smul' := by
    intro a φ
    simp only [impulse_path _ _ _ _ _ _ _ (stressEntry_smooth _ _ _ _).continuous,
      stressEntry_eq, map_smul, ContinuousMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
      integral_const_mul, RingHom.id_apply]
    ring

def primarySource (D γ Q τ : ℝ) (d : ι → ℝ) : Primary ι → Residual :=
  value 0 fun a y => ∑ i, ∑ j,
    componentImpulse D γ (travelLength Q (d a.1)) τ a.2 i j y

theorem primarySource_apply (D γ Q τ : ℝ) (d : ι → ℝ) (o : Primary ι) (φ : SpatialTest) :
    primarySource D γ Q τ d o φ =
      ∑ i, ∑ j, primaryImpulse D γ Q τ d i j (stressEntry D φ i j) o := by
  rcases o with ⟨⟩ | ⟨a,y⟩
  · simp [primarySource,primaryImpulse,value]
  · simp only [primarySource,primaryImpulse,value,Sum.elim_inr,Function.uncurry_apply_pair,
      LinearMap.sum_apply]
    rfl

theorem primarySource_continuous [TopologicalSpace ι] [DiscreteTopology ι]
    (D γ Q τ : ℝ) (d : ι → ℝ) (φ : SpatialTest) :
    Continuous (fun o => primarySource D γ Q τ d o φ) := by
  simp_rw [primarySource_apply]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    primaryImpulse_continuous _ _ _ _ _ _ _ (stressEntry_smooth _ _ i j).continuous

variable [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι]
    {w : ι → Dir → Torus → ℝ}

theorem primarySource_mean {S : ι → Finset Freq} {p : ι → Torus → ℝ} {H : ι → TensorField}
    (hD : 0 < D) (hg : 0 < γ) (Q τ : ℝ) (hd : ∀ b, 0 < d b)
    [IsFiniteMeasure (primaryLaw D γ Q d w)]
    (hw : ∀ b e, w b e ∈ band (S b)) (hp : ∀ b e x, 0 ≤ w b e x)
    (he : ∀ b x i j, ∑ e, averagePath D (travelLength Q (d b)) e (w b e) x * dyad e i j =
      H b i j x + p b x * Hill.axis i j)
    (hH : ∀ b, SmoothTensor (H b)) (hsm : ∀ b, SmoothScalar (p b)) (φ : SpatialTest) :
    (∫ o, primarySource D γ Q τ d o φ ∂primaryLaw D γ Q d w) =
      τ * ∑ b, ∫ x, ⟪φ.val x, D⁻¹ • tensorDiv (H b) x⟫ ∂boxVolume D⁻¹ := by
  have hi (i j : Axis) : Integrable (primaryImpulse D γ Q τ d i j (stressEntry D φ i j))
      (primaryLaw D γ Q d w) :=
    (primaryImpulse_continuous _ _ _ _ _ _ _ (stressEntry_smooth _ _ i j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [primarySource_apply]
  rw [← matrixIntegral_sum hi]
  simp_rw [primaryImpulse_mean hD hg Q τ hd hw hp he _ _ (stressEntry_smooth D φ _ _).continuous,
    ← Finset.mul_sum]
  congr 1
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => stressAction hD (hH b) (hsm b) φ

end CriticalNS.Scheme
