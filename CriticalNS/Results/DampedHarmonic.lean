module

public import CriticalNS.Results.DampedTestCover
public import CriticalNS.Foundation.SliceDivergence

/-!
# 涡量支撑以外的分布调和性

先把支撑定义中的局部旋度配对传到整个补集，再交换光滑测试函数的
两个偏导。每一时刻只需速度切片可积和弱无散，不要求切片本身可微。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Fourier
open scoped Real ENNReal

variable {u : Velocity} {v : Slice} {K : Set Torus} {ψ : Torus → ℝ} {E : ℝ → ℝ} {t : ℝ}

theorem tsupport_partialX_subset (ψ : Torus → ℝ) (j : Axis) :
    tsupport (partialX j ψ) ⊆ tsupport ψ := by
  refine closure_minimal ?_ (isClosed_tsupport ψ)
  intro x hx
  exact by_contra fun h => hx (partialX_of_notMem_tsupport h j)

theorem integrable_component_test (hv : MemLp v 1 dx) (hψ : SmoothScalar ψ) (i : Axis) :
    Integrable (fun x => v x i * ψ x) dx :=
  (memLp_component hv i).integrable_mul (hψ.memLp ∞)

theorem integral_partialX_sub_test (hv : MemLp v 1 dx) {f g : Torus → ℝ}
    (hf : SmoothScalar f) (hg : SmoothScalar g) (i j : Axis) :
    (∫ x, v x i * partialX j (f-g) x ∂dx) =
      (∫ x, v x i * partialX j f x ∂dx) - ∫ x, v x i * partialX j g x ∂dx := by
  have he : partialX j (f-g) = partialX j f - partialX j g := partialX_sub hf hg j
  simp only [he,Pi.sub_apply,mul_sub]
  exact integral_sub (integrable_component_test hv (hf.partialX j) i)
    (integrable_component_test hv (hg.partialX j) i)

theorem curlOff_of_support (hv : MemLp v 1 dx) (hk : curlSupport v ⊆ K) : CurlOff K v := by
  intro ψ hψ hs i j
  let P := fun f : Torus → ℝ =>
    (∫ x, v x j * partialX i f x ∂dx) = (∫ x, v x i * partialX j f x ∂dx)
  change P ψ
  apply smooth_test_of_local hψ
  · simp [P,partialX]
  · intro f g hf hg h₁ h₂
    unfold P at *
    rw [integral_partialX_sub_test hv hf hg,integral_partialX_sub_test hv hf hg,h₁,h₂]
  intro x hx
  have h : x ∉ curlSupport v := fun h => hs hx (hk h)
  obtain ⟨U,hU,hx',ht⟩ := not_not.mp h
  exact ⟨U,hU,hx',fun f hf hs => ht f hf hs i j⟩

theorem curlOff_iff_support (hv : MemLp v 1 dx) (hk : IsClosed K) :
    CurlOff K v ↔ curlSupport v ⊆ K :=
  ⟨fun h => h.subset hk,curlOff_of_support hv⟩

theorem CurlOff.harmonic (h : CurlOff K v) (hv : MemLp v 1 dx)
    (hd : ∀ f, SmoothScalar f → (∫ x, ∑ j, v x j * partialX j f x ∂dx) = 0)
    (hψ : SmoothScalar ψ) (hs : tsupport ψ ⊆ Kᶜ) (i : Axis) :
    (∫ x, v x i * laplacianX ψ x ∂dx) = 0 := by
  have hh (j : Axis) :
      (∫ x, v x i * partialX j (partialX j ψ) x ∂dx) =
        ∫ x, v x j * partialX j (partialX i ψ) x ∂dx := by
    rw [h _ (hψ.partialX j) ((tsupport_partialX_subset ψ j).trans hs) j i,
      partialX_comm hψ i j]
  have hz := hd _ (hψ.partialX i)
  simp only [laplacianX,Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_component_test hv ((hψ.partialX j).partialX j) i]
  rw [integral_finsetSum _ fun j _ => integrable_component_test hv ((hψ.partialX i).partialX j) j] at hz
  exact (Finset.sum_congr rfl fun j _ => hh j).trans hz

theorem Profile.harmonic_off (h : Profile E u) (hk : curlSupport (u t) ⊆ K)
    (hψ : SmoothScalar ψ) (hs : tsupport ψ ⊆ Kᶜ) (i : Axis) :
    (∫ x, u t x i * laplacianX ψ x ∂dx) = 0 := by
  have hv : MemLp (u t) 1 dx := (h.memLp_two t).mono_exponent (by norm_num)
  exact (curlOff_of_support hv hk).harmonic hv (fun _ => h.solenoidal_slice t) hψ hs i

theorem harmonic_localized
    (h : ∀ E : ℝ → ℝ, LipEnergy E → ∀ x₀ : Torus, ∀ {c : ℝ}, 0 < c →
      ∃ u : Velocity, Profile E u ∧
        ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)})
    (hE : LipEnergy E) (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧ ∀ t,
      let K := closure {x | flatDist x x₀ < c * √(E t)}
      curlSupport (u t) ⊆ K ∧ ∀ ψ, SmoothScalar ψ → tsupport ψ ⊆ Kᶜ →
        ∀ i, (∫ x, u t x i * laplacianX ψ x ∂dx) = 0 := by
  obtain ⟨u,hu,hcurl⟩ := h E hE x₀ hc
  exact ⟨u,hu,fun t => ⟨hcurl t,fun _ => hu.harmonic_off (hcurl t)⟩⟩

end CriticalNS
