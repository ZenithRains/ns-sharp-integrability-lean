module

public import CriticalNS.Uniqueness.SobolevVector
public import CriticalNS.Uniqueness.SobolevLowLp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! 三维单位环面上的临界 Sobolev 嵌入，保持弱导数定义。指数与导数系数分别是 3p/(3-p) 与 p/(3-p)。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Sobolev

open CriticalNS.Fourier MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {u : Slice} {g : Axis → Slice} {p : ℝ}

theorem embedding (hp : 1 ≤ p) (ht : p < 3) (hu : MemLp u (ENNReal.ofReal p) dx)
    (hg : ∀ j, MemLp (g j) (ENNReal.ofReal p) dx) (hd : ∀ j, WeakPartial j u (g j)) :
    eLpNorm u (ENNReal.ofReal (3*p/(3-p))) dx ≤ eLpNorm u (ENNReal.ofReal p) dx +
      ENNReal.ofReal (p/(3-p)) * ∑ j, eLpNorm (g j) (ENNReal.ofReal p) dx :=
  gradient_limit (by simpa using ENNReal.ofReal_le_ofReal hp) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hu hg hd fun _ => smooth_embedding hp ht

theorem embedded_memLp (hp : 1 ≤ p) (ht : p < 3) (hu : MemLp u (ENNReal.ofReal p) dx)
    (hg : ∀ j, MemLp (g j) (ENNReal.ofReal p) dx) (hd : ∀ j, WeakPartial j u (g j)) :
    MemLp u (ENNReal.ofReal (3*p/(3-p))) dx := by
  have hsum : (∑ j, eLpNorm (g j) (ENNReal.ofReal p) dx) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun j _ => (hg j).eLpNorm_ne_top
  exact (embedding hp ht hu hg hd).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hu.eLpNorm_lt_top,
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum).lt_top⟩)

theorem one_to_three_halves (hu : MemLp u 1 dx) (hg : ∀ j, MemLp (g j) 1 dx)
    (hd : ∀ j, WeakPartial j u (g j)) :
    eLpNorm u (3/2) dx ≤ eLpNorm u 1 dx + (1/2) * ∑ j, eLpNorm (g j) 1 dx :=
  gradient_limit le_rfl ENNReal.one_ne_top
    (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) hu hg hd fun _ => smooth_one

theorem three_halves_to_three (hu : MemLp u (3/2) dx) (hg : ∀ j, MemLp (g j) (3/2) dx)
    (hd : ∀ j, WeakPartial j u (g j)) :
    eLpNorm u 3 dx ≤ eLpNorm u (3/2) dx + ∑ j, eLpNorm (g j) (3/2) dx := by
  have he : ENNReal.ofReal (3/2) = 3/2 := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [← he] at hu hg
  have h := embedding (p := 3/2) (by norm_num) (by norm_num) hu hg hd
  rw [he, show (3:ℝ)*(3/2)/(3-3/2)=3 by norm_num, show (3/2:ℝ)/(3-3/2)=1 by norm_num,
    ENNReal.ofReal_one, one_mul, ENNReal.ofReal_ofNat] at h
  exact h

theorem two_to_six (hu : MemLp u 2 dx) (hg : ∀ j, MemLp (g j) 2 dx)
    (hd : ∀ j, WeakPartial j u (g j)) :
    eLpNorm u 6 dx ≤ eLpNorm u 2 dx + 2 * ∑ j, eLpNorm (g j) 2 dx := by
  simpa only [show (3:ℝ)*2/(3-2)=6 by norm_num, show (2:ℝ)/(3-2)=2 by norm_num,
    ENNReal.ofReal_ofNat] using embedding (p := 2) (g := g) (by norm_num) (by norm_num)
    (by simpa using hu) (by simpa using hg) hd

end CriticalNS.Sobolev
