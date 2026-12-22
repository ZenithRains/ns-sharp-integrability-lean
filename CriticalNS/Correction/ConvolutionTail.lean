module

public import CriticalNS.Correction.KernelTail
public import CriticalNS.Correction.PositionTail
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 在加法的原像上分离两个尾项，正核和频带核保留各自的衰减。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem split_tail {f : X → ℝ} {g : Y → ℝ} (hf : Integrable f μ)
    (hg : Integrable g ν) (hp : ∀ x, 0 ≤ f x) (hq : ∀ y, 0 ≤ g y)
    {A : Set X} {B : Set Y} {T : Set (X × Y)} (ht : ∀ p ∈ T, p.1 ∈ A ∨ p.2 ∈ B) :
    (∫ p in T, f p.1 * g p.2 ∂μ.prod ν) ≤
      (∫ x in A, f x ∂μ) * (∫ y, g y ∂ν) + (∫ x, f x ∂μ) * ∫ y in B, g y ∂ν := by
  have h : T ⊆ A ×ˢ univ ∪ univ ×ˢ B := fun p hx =>
    (ht p hx).imp (fun ha => ⟨ha,trivial⟩) (fun hb => ⟨trivial,hb⟩)
  have hi : Integrable (fun p : X × Y => f p.1 * g p.2) (μ.prod ν) := hf.mul_prod hg
  apply (integral_mono_measure ((Measure.restrict_mono h le_rfl).trans (Measure.restrict_union_le _ _))
    (ae_of_all _ fun p => mul_nonneg (hp p.1) (hq p.2))
    (Integrable.add_measure hi.integrableOn hi.integrableOn)).trans_eq
  rw [integral_add_measure hi.integrableOn hi.integrableOn,setIntegral_prod_mul,
    setIntegral_prod_mul, Measure.restrict_univ, Measure.restrict_univ]

end

section
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [Measure.IsAddRightInvariant μ]
theorem convolution_set {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    {S : Set X} (hs : MeasurableSet S) :
    (∫ x in S, ∫ y, f (x-y) * g y ∂μ ∂μ) =
    ∫ p in {p : X × X | p.1 + p.2 ∈ S}, f p.1 * g p.2 ∂μ.prod μ := by
  let T : Set (X × X) := {p : X × X | p.1 + p.2 ∈ S}
  have hT : MeasurableSet T := (continuous_fst.add continuous_snd).measurable hs
  let F : X × X → ℝ := (S ×ˢ univ).indicator (fun p => f (p.1 - p.2) * g p.2)
  let G : X × X → ℝ := T.indicator (fun p => f p.1 * g p.2)
  have hF_cont : Continuous (fun p : X × X => f (p.1 - p.2) * g p.2) :=
    (hf.comp (continuous_fst.sub continuous_snd)).mul (hg.comp continuous_snd)
  have hG_cont : Continuous (fun p : X × X => f p.1 * g p.2) :=
    (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  have hF_int : Integrable F (μ.prod μ) :=
    (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      (hs.prod MeasurableSet.univ)
  have hG_int : Integrable G (μ.prod μ) :=
    (hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hT
  calc
    (∫ x in S, ∫ y, f (x - y) * g y ∂μ ∂μ)
      = ∫ x, S.indicator (fun x => ∫ y, f (x - y) * g y ∂μ) x ∂μ :=
        (integral_indicator hs).symm
    _ = ∫ x, ∫ y, F (x, y) ∂μ ∂μ := by
        congr 1 with x
        by_cases hx : x ∈ S
        · simp [F, hx]
        · simp [F, hx]
    _ = ∫ p, F p ∂μ.prod μ := (integral_prod F hF_int).symm
    _ = ∫ y, ∫ x, F (x, y) ∂μ ∂μ := integral_prod_symm F hF_int
    _ = ∫ y, ∫ x, G (x, y) ∂μ ∂μ := by
        congr 1 with y
        rw [← integral_add_right_eq_self (fun x => F (x, y)) y]
        congr 1 with x
        by_cases hxy : x + y ∈ S
        · simp [F, G, T, hxy]
        · simp [F, G, T, hxy]
    _ = ∫ p, G p ∂μ.prod μ := (integral_prod_symm G hG_int).symm
    _ = ∫ p in T, f p.1 * g p.2 ∂μ.prod μ := integral_indicator hT

end

variable {D d d₀ ρ : ℝ} {s t : Set Torus} {F : TensorField}

theorem positiveAverage_tail (hD : 0 < D) (hd : 0 < d) (hr : 0 < ρ)
    (hF : SmoothTensor F) (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, ∀ y ∉ t, ρ ≤ D * flatDist x y) :
    (∫ x in s, positiveAverage (d/D) F x ∂boxVolume D⁻¹) ≤
      upperMass * tailCost / (ρ/d)^11 * tensorMass (boxVolume D⁻¹) F +
      (∫ z, positiveKernel z) * tensorMass ((boxVolume D⁻¹).restrict t) F := by
  have hh := div_pos hd hD
  have hm : FiniteSymbol (positiveSymbol (d/D)) := actual_kernel.finite hh
  have hf := (continuous_tensorValue hF).norm
  have hi := hf.integrable_of_hasCompactSupport (μ := dx) (HasCompactSupport.of_compactSpace _)
  let A := {z : Torus | ρ/D ≤ flatDist z 0}
  have hA : MeasurableSet A := measurableSet_le measurable_const (continuous_flatDist 0).measurable
  have ht := positive_tail hh (div_pos hr hd) hA (by
    rw [show d/D * (ρ/d) = ρ/D by field_simp]
    exact fun _ hz => hz)
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  have he := split_tail (A := A) (B := t) (T := {p : Torus × Torus | p.1+p.2 ∈ s})
    ((hm.smooth_kernel.memLp 1).integrable le_rfl) hi
    (fun x => actual_kernel.kernel_nonneg hh x) (fun _ => norm_nonneg _) (by
      rintro ⟨z,y⟩ hz
      by_cases hy : y ∈ t
      · exact Or.inr hy
      left
      have h := hsep (z+y) hz y hy
      rw [← flatDist_sub (z+y) y y,add_sub_cancel_right,sub_self,mul_comm] at h
      exact (div_le_iff₀ hD).mpr h)
  rw [show (∫ z, kernel (positiveSymbol (d/D)) z ∂dx) = ∫ z, positiveKernel z from
    actual_kernel.kernel_mass hh] at he
  rw [tensorMass_box hD, tensorMass_restrict_box hD,boxVolume,inv_pow,inv_inv,
    Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  simp only [positiveAverage,hm.scalar_eq_integral hi]
  rw [convolution_set hm.smooth_kernel.continuous hf hs]
  refine (mul_le_mul_of_nonneg_left (he.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right ht (tensorMass_nonneg dx F)) _)) (pow_nonneg hD.le 3)).trans_eq ?_
  unfold tensorMass
  ring

theorem positionAverage_tail (hD : 0 < D) (h₀ : 0 < d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y) (j p : ℕ) :
    (∫ x in s, positiveAverage (wavelength d₀ j/D) (positionBand D d₀ j F) x ∂boxVolume D⁻¹) ≤
      upperMass * tailCost / (ρ/wavelength d₀ j)^11 *
        tensorMass (boxVolume D⁻¹) (positionBand D d₀ j F) +
      (∫ z, positiveKernel z) * (positionMoment p [] / (1+ρ/wavelength d₀ j)^p *
        tensorMass (boxVolume D⁻¹) F) := by
  let t := {z : Torus | ∀ y, tensorValue F y ≠ 0 → ρ ≤ D * flatDist z y}
  have ht : IsClosed t := by
    simp only [t, ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.mul (continuous_flatDist y))
  have hg : ∀ x ∈ s, ∀ z ∉ t, ρ ≤ D * flatDist x z := by
    intro x hx z hz
    by_contra! h
    apply hz
    intro y hy
    linarith [hsep x hx y hy, mul_le_mul_of_nonneg_left (flatDist_triangle x z y) hD.le]
  exact (positiveAverage_tail hD (wavelength_pos h₀ j) hr (positionBand_smooth hD h₀ j F)
    hs hg).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (positionBand_tail hD h₀ hr.le hF ht.measurableSet (fun _ hz => hz) j p)
      (integral_nonneg fun z => (kernel_pos z).le)) _)

end CriticalNS.Scheme
