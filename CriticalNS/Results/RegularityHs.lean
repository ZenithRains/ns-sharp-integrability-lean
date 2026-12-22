module

public import CriticalNS.Uniqueness.RegularityCubes
public import CriticalNS.Uniqueness.RegularityControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 式 (other1)。时间连续性由低频 L² 收敛和高频一致小量给出，
不使用方程或时间支撑。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Regularity

open MeasureTheory Filter CriticalNS.Fourier
open scoped Real Topology

variable {s p M : ℝ} {u : Velocity} {E : ℝ → ℝ}

/-- 单位环面 Sobolev 范数的平方以 (1+4π²|k|²)^s 加权。
显式列出差的可和性，以避免不可和级数的默认取值。 -/
def ContinuousHs (s : ℝ) (u : Velocity) : Prop :=
  (∀ t, MemLp (u t) 2 dx ∧ Summable (mode s (u t))) ∧
  (∀ r t, Summable (mode s (u r - u t))) ∧
  ∀ t, Tendsto (fun r => ∑' k, mode s (u r - u t) k) (𝓝 t) (𝓝 0)

theorem decay_eq (p s : ℝ) : decay p s = 5-2*s-6/p := by
  unfold decay loss
  ring

theorem hs_exponent (hs : 0 ≤ s) (hs' : s < 1/2) :
    let p := 6/(9/2-s)
    1 < p ∧ p < 3/2 ∧ decay p s = 1/2-s := by
  have hp : 0 < 9/2-s := by linarith
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  constructor
  · rw [div_lt_iff₀ hp]
    linarith
  rw [decay_eq]
  field_simp
  ring

theorem eventual_Hs (h₂ : ContinuousLp 2 u) (hs : 0 ≤ s) (hp : 1 < p) (hp' : p ≤ 2)
    (ha : 0 < decay p s) (t : ℝ)
    (hg : ∀ᶠ r in 𝓝 t, gradientControl p M (u r - u t)) :
    Tendsto (fun r => ∑' k, mode s (u r - u t) k) (𝓝 t) (𝓝 0) := by
  have h₀ := (tendsto_rpow_neg_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁ : Tendsto (fun n : ℕ => tailCost (decay p s) (shellCost p s M) *
      (n:ℝ)^(-decay p s)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h₀.const_mul (tailCost (decay p s) (shellCost p s M))
  have hm (r : ℝ) : MemLp (u r - u t) 2 dx := by simpa using (h₂.memLp r).sub (h₂.memLp t)
  have ht : Tendsto (fun r => (eLpNorm (u r - u t) 2 dx).toReal^2) (𝓝 t) (𝓝 0) := by
    simpa using (diff_norm_limit h₂ t).pow 2
  refine tendsto_order.mpr ⟨fun a h => Eventually.of_forall fun r =>
    h.trans_le (tsum_nonneg (mode_nonneg s _)),?_⟩
  intro ε hε
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (h₁.eventually (gt_mem_nhds (half_pos hε)))).exists
  let A := (1+(2*π)^2 * (3*(n:ℝ)^2))^s
  have hl : Tendsto (fun r => A * (eLpNorm (u r-u t) 2 dx).toReal^2) (𝓝 t) (𝓝 0) := by
    simpa using ht.const_mul A
  filter_upwards [hg,hl.eventually (gt_mem_nhds (half_pos hε))] with r hr hlow
  have hh := (mode_bound hs ha hn ((hm r).integrable (by norm_num)) hp hp' hr).2
  exact hh.trans_lt ((add_lt_add ((mode_low_sum hs (hm r) n).trans_lt hlow) hn').trans_eq
    (add_halves ε))

theorem hs_of_continuous (h₂ : ContinuousLp 2 u) (h : ContinuousW1p p u)
    (hs : 0 ≤ s) (hp : 1 < p) (hp' : p ≤ 2) (ha : 0 < decay p s) :
    ContinuousHs s u := by
  have hm (r : ℝ) : MemLp (u r) 2 dx := by simpa using h₂.memLp r
  have hi (r : ℝ) := (hm r).integrable (by norm_num)
  have hc (t : ℝ) : ∃ M, gradientControl p M (u t) := by
    obtain ⟨A,_,hA⟩ := compact_control h hp.le (isCompact_singleton (x:=t))
    exact ⟨A,hA t rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro t
    obtain ⟨A,hA⟩ := hc t
    exact ⟨hm t,(mode_bound hs ha (n:=1) le_rfl (hi t) hp hp' hA).1⟩
  · intro r t
    obtain ⟨A,hA⟩ := hc r
    obtain ⟨B,hB⟩ := hc t
    exact (mode_bound hs ha (n:=1) le_rfl ((hi r).sub (hi t)) hp hp'
      (hA.sub hB hp.le (hi r) (hi t))).1
  · intro t
    obtain ⟨A,_,hA⟩ := compact_control h hp.le (isCompact_closedBall t 1)
    refine eventual_Hs (M:=A+A) h₂ hs hp hp' ha t ?_
    filter_upwards [Metric.closedBall_mem_nhds t zero_lt_one] with r hr
    exact (hA r hr).sub (hA t (Metric.mem_closedBall_self zero_le_one)) hp.le (hi r) (hi t)

theorem continuous_Hs (h₂ : ContinuousLp 2 u)
    (h : ∀ p : ℝ, 1 ≤ p → p < 3/2 → ContinuousW1p p u) (hs : 0 ≤ s) (hs' : s < 1/2) :
    ContinuousHs s u := by
  obtain ⟨hp,hq,ha⟩ := hs_exponent hs hs'
  exact hs_of_continuous h₂ (h _ hp.le hq) hs hp (hq.le.trans (by norm_num))
    (ha.symm ▸ sub_pos.mpr hs')

theorem profile_Hs (h : Profile E u) (hs : 0 ≤ s) (hs' : s < 1/2) :
    ContinuousHs s u :=
  continuous_Hs (h.continuous_lp 2 (by norm_num) (by norm_num)) h.continuous_w1p hs hs'

end CriticalNS.Regularity
