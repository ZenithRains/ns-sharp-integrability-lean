module

public import CriticalNS.Correction.LayerStress
public import CriticalNS.Vortex.BogovskiiCoords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 径向截断的整向量梯度由有序方向偏导的对偶范数控制，避免逐分量的 √3。 -/
@[expose] public section
noncomputable section
namespace CriticalNS

open Set Metric MeasureTheory Chart Bogovskii CriticalNS.Fourier
open scoped Real ContDiff

namespace Radial

variable {r a b s D : ℝ} {f : Vec → ℝ}

theorem norm_gradientX_partials_period (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) (l : List Axis) (x : Torus) :
    ‖gradientX (partials l (period f)) x‖ ≤ ‖iteratedFDeriv ℝ (l.length+1) f (rep x)‖ := by
  rw [partials_period hr hs hf,norm_gradientX_period hr ((tsupport_dirs _ _).trans hs)
    (contDiff_dirs hf _)]
  have he : ((l.map Hill.axis).map norm).prod = 1 := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,List.map_cons,List.prod_cons,Hill.axis_norm,one_mul,ih]
  refine (norm_iterated_dirs hf _ _ _).trans_eq ?_
  rw [he,one_mul,List.length_map,Nat.add_comm]

theorem cutoff_gradient_partials_scaled (hD : 0 < D) (hs : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2) (l : List Axis) (x : Torus) :
    ‖gradientX (partials l (cutoff D a b)) x‖ ≤
      s/b * (cost (l.length+1) * (D/s)^(l.length+1)) := by
  have hb := hs.trans_le hsb
  have h := div_pos hb hD
  have hf := shell_smooth (div_pos (hs.trans_le hsa) hD) h
  rw [cutoff_period hD hb hr]
  rw [add_div] at hr
  refine (norm_gradientX_partials_period hr (shell_support h) hf l x).trans
    ((shell_bound_scaled (div_pos hs hD) (div_le_div_of_nonneg_right hsa hD.le)
      (div_le_div_of_nonneg_right hsb hD.le) _ (Nat.succ_ne_zero _)).trans_eq ?_)
  rw [div_eq_mul_inv _ ((s/D)^(l.length+1)),← inv_pow,inv_div,
    show s/D / (b/D) = s/b by field_simp]

end Radial

namespace Fourier

open Radial

variable {D R i j : ℝ}

structure CutJet (r : ℝ) (K : ℕ → ℝ) (χ : Torus → ℝ) : Prop where
  smooth : SmoothScalar χ
  outside : ∀ x, r < flatDist x 0 → χ x = 0
  value : ∀ l : List Axis, ∀ x, |partials l χ x| ≤ K l.length / r^l.length
  grad : ∀ l : List Axis, ∀ x, ‖gradientX (partials l χ) x‖ ≤ K (l.length+1) / r^(l.length+1)

theorem layerCut_jet (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    CutJet (R/D) (layerCutCost n i j) (layerCut n D R i j) := by
  have hd : 0 < D := by linarith
  have hw := mul_pos (sub_pos.mpr hij) (zeta_pos n)
  have he (k : ℕ) : cost k * (D/((j-i)*zeta n*R))^k = layerCutCost n i j k / (R/D)^k := by
    rw [layerCutCost,layerFactor,div_pow,mul_pow,inv_pow,div_pow]
    field_simp
  refine ⟨layerCut_smooth n hR hD hi hij hj,?_,?_,?_⟩
  · intro x hx
    exact layerCut_outside n hR hd hij x
      (((layer_bounds n hR hd (hi.trans hij.le) hj).2).trans_lt hx)
  · exact fun l x => (layerCut_partials n hR hD hi hij hj l x).trans_eq (he _)
  · intro l x
    obtain ⟨hb,hba⟩ := layer_width n hR hi hij hj
    refine le_trans ?_ (he _).le
    simpa only [layerCut,div_self hb.ne',one_mul] using cutoff_gradient_partials_scaled hd hb hba le_rfl
      (by rw [layer_gap]; exact layer_small n hR hD (hi.trans hij.le) hj) l x

end Fourier

end CriticalNS
