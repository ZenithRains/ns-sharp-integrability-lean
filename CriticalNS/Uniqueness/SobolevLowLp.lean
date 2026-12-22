module

public import CriticalNS.Uniqueness.KernelYoungLp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! 低通近似在全部有限指数上强收敛。核的质量与一阶矩只控制逼近误差，最终 Sobolev 常数无需它们。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology FourierTransform


variable {p : ℝ≥0∞} {u v : Slice}

theorem eLpNorm_low_sub_le {r δ L : ℝ} (hp : 1 ≤ p) (ht : p ≠ ∞) (hr : 0 < r)
    (hu : Integrable u dx) (hv : Integrable v dx)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hl : ∀ x y, ‖v y - v x‖ ≤ δ + L * flatDist x y) :
    eLpNorm (vectorMultiplier (lowSymbol r) u - u) p dx ≤
      (ENNReal.ofReal (∫ y, ‖𝓕⁻ lowProfile y‖) + 1) * eLpNorm (u-v) p dx +
      ENNReal.ofReal ((∫ y, ‖𝓕⁻ lowProfile y‖) * δ +
        (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L) := by
  let T := vectorMultiplier (lowSymbol r)
  have hm := finite_lowSymbol hr
  have he : vectorMultiplier (lowSymbol r) u - u = (T (u - v) - (u-v)) + (T v - v) := by
    unfold T
    rw [hm.vector_sub_integrable hu hv]
    abel
  rw [he, add_mul, one_mul]
  refine (eLpNorm_add_le hp).trans (add_le_add ((eLpNorm_sub_le hp).trans
    (add_le_add ((hm.eLpNorm_vector_le hp ht (hu.sub hv)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (integral_abs_low hr)) _)) le_rfl)) ?_)
  have h := eLpNorm_le_of_ae_bound (p := p) (((hm.smooth_vector v).integrable.sub hv).aestronglyMeasurable)
    (ae_of_all _ (norm_low_sub_le_modulus hr hv hδ hL hl))
  simpa only [measure_univ, ENNReal.one_rpow, one_mul] using h

theorem strongLimit_low_lp (hp : 1 ≤ p) (ht : p ≠ ∞) (hu : MemLp u p dx)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    StrongLimit dx p (fun n => vectorMultiplier (lowSymbol (r n)) u) u := by
  let _ : dx.Regular := by unfold dx; infer_instance
  let M := ∫ y, ‖𝓕⁻ lowProfile y‖
  let J := ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  refine ⟨fun n => ((finite_lowSymbol (hr n)).smooth_vector u).memLp p, hu, ?_⟩
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun n => ha.trans_le bot_le, fun b hb => ?_⟩
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have hat := (hab.trans_le le_top).ne
  let ε := a.toReal
  have hε : 0 < ε := ENNReal.toReal_pos ha.ne' hat
  let δ := ε / (4*M + 2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨v,_,hv,hvc,hvi⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le ht (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨L,hL,hl⟩ := exists_flat_modulus hvc hδ
  have hz : Tendsto (fun n => 2*π*r n * J * L) atTop (𝓝 0) := by
    simpa using ((hlim.const_mul (2*π)).mul_const J).mul_const L
  filter_upwards [hz.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hδe : δ * (4*M + 2) = ε := div_mul_cancel₀ _ (by positivity)
  refine (eLpNorm_low_sub_le hp ht (hr n) (hu.integrable hp)
    (hvi.integrable hp) hδ.le hL hl).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_right hv _) le_rfl) (lt_of_le_of_lt ?_ hab)
  change (ENNReal.ofReal M + 1) * ENNReal.ofReal δ +
    ENNReal.ofReal (M*δ + 2*π*r n*J*L) ≤ a
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hM zero_le_one,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
      (by positivity) (by have := hr n; positivity)]
  exact (ENNReal.ofReal_le_ofReal (show (M+1)*δ + (M*δ + 2*π*r n*J*L) ≤ ε by linarith)).trans_eq
    (ENNReal.ofReal_toReal hat)

theorem exists_smooth_weakPartials_lp {k : ℕ} {g : List Axis → Slice}
    (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hg : ∀ l, l.length ≤ k → MemLp (g l) p dx)
    (hd : ∀ l, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ Y : ℕ → Slice, (∀ n, SmoothSlice (Y n)) ∧
      ∀ l : List Axis, l.length ≤ k →
        StrongLimit dx p (fun n => partialsSlice l (Y n)) (g l) := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr n : 0 < r n := by unfold r; positivity
  have hm n := finite_lowSymbol (hr n)
  refine ⟨fun n => vectorMultiplier (lowSymbol (r n)) (g []),
    fun n => (hm n).smooth_vector _, fun l hl => ?_⟩
  have he n := (hm n).vector_weakPartials (fun i hi => (hg i hi).integrable hp) hd l hl
  simp_rw [he]
  exact strongLimit_low_lp hp ht (hg l hl) hr tendsto_one_div_add_atTop_nhds_zero_nat

theorem exists_smooth_gradient_lp {g : Axis → Slice}
    (hp : 1 ≤ p) (ht : p ≠ ∞) (hu : MemLp u p dx)
    (hg : ∀ j, MemLp (g j) p dx) (hd : ∀ j, WeakPartial j u (g j)) :
    ∃ Y : ℕ → Slice, (∀ n, SmoothSlice (Y n)) ∧ StrongLimit dx p Y u ∧
      ∀ j, StrongLimit dx p (fun n => partialSlice j (Y n)) (g j) := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr n : 0 < r n := by unfold r; positivity
  have hm n := finite_lowSymbol (hr n)
  refine ⟨fun n => vectorMultiplier (lowSymbol (r n)) u, fun n => (hm n).smooth_vector _,
    strongLimit_low_lp hp ht hu hr tendsto_one_div_add_atTop_nhds_zero_nat, fun j => ?_⟩
  have he n := (hm n).vector_weakPartial (hu.integrable hp) ((hg j).integrable hp) (hd j)
  simp_rw [he]
  exact strongLimit_low_lp hp ht (hg j) hr tendsto_one_div_add_atTop_nhds_zero_nat

theorem gradient_limit {q c : ℝ≥0∞} {g : Axis → Slice}
    (hp : 1 ≤ p) (ht : p ≠ ∞) (hc : c ≠ ∞) (hu : MemLp u p dx)
    (hg : ∀ j, MemLp (g j) p dx) (hd : ∀ j, WeakPartial j u (g j))
    (hs : ∀ v, SmoothSlice v → eLpNorm v q dx ≤
      eLpNorm v p dx + c * ∑ j, eLpNorm (partialSlice j v) p dx) :
    eLpNorm u q dx ≤ eLpNorm u p dx + c * ∑ j, eLpNorm (g j) p dx := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨Y,hY,hf,hg'⟩ := exists_smooth_gradient_lp hp ht hu hg hd
  have hf' := hf.tendsto.eNorm
  simp only [Lp.eNorm_toLp] at hf'
  have hl : Tendsto (fun n => ∑ j, eLpNorm (partialSlice j (Y n)) p dx)
      atTop (𝓝 (∑ j, eLpNorm (g j) p dx)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    simpa only [Lp.eNorm_toLp] using (hg' j).tendsto.eNorm
  exact ((hf.eLpNorm_le_liminf (zero_lt_one.trans_le hp).ne' q).trans
    (liminf_le_liminf (.of_forall fun n => hs _ (hY n)))).trans_eq
      (hf'.add (ENNReal.Tendsto.const_mul (a := c) hl (.inr hc))).liminf_eq

end CriticalNS.Fourier
