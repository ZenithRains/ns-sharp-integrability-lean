module

public import Hexagon.PhysicalLocalJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
第 5 节的局域化在上确界端点只需内球上的输入。切片的有序坐标偏导可取任意阶，
每个乘法项保留其局部常数。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier
open Set MeasureTheory Segment Chart Damped

variable {χ : Torus → ℝ} {u : Slice} {r D R : ℝ} {K : ℕ → ℝ}

theorem CutRule.point_on {F : (Torus → ℝ) → Slice → Slice} {G : (Torus → ℝ) → Torus → ℝ}
    (H : CutRule F G) (hr : 0 ≤ r) (hχ : SmoothScalar χ)
    (hs : ∀ x, r < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (l : List Axis) (A N : ℕ → ℝ)
    (hA : ∀ a : List Axis, a.length ≤ l.length → ∀ x, G (partials a χ) x ≤ A a.length)
    (hN : ∀ b : List Axis, b.length ≤ l.length →
      ∀ x, flatDist x 0 ≤ r → ‖partialsSlice b u x‖ ≤ N b.length) (x : Torus) :
    ‖partialsSlice l (F χ u) x‖ ≤ leibnizSum l.length (fun a b => A a * N b) := by
  refine H.leibniz (fun v => ‖v x‖) (fun _ _ => norm_add_le _ _) hχ hu l _ ?_
  intro a b hab
  have ha := hA a (by omega) x
  have ha₀ := (H.nonneg _ _).trans ha
  rcases le_or_gt (flatDist x 0) r with hx | hx
  · exact (H.norm _ _ _).trans (mul_le_mul ha (hN b (by omega) x hx) (norm_nonneg _) ha₀)
  · have hb₀ := (norm_nonneg _).trans (hN b (by omega) 0 (by rwa [flatDist_self]))
    rw [H.outside (partials_outside hs a) _ _ hx,norm_zero]
    exact mul_nonneg ha₀ hb₀

theorem CutJet.point_on (H : CutJet r K χ) (hr : 0 < r) (hr' : r < 1/2)
    (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length →
      ∀ x, flatDist x 0 ≤ r → ‖partialsSlice b u x‖ ≤ N b.length) (x : Torus) :
    ‖partialsSlice l (unitLocal hr χ u) x‖ ≤ unitLocalCost r K curlTopFactor N l.length := by
  have h₀ : r/16 ≤ r := by linarith
  have hv := cutoffCross_smooth H.smooth hu
  have hs := cutoffCross_outside H.outside u
  have hc := unitCurlAdj_smooth hr h₀ hr' hv hs
  change ‖partialsSlice l (cutoffMul χ u + unitCurlAdj hr (cutoffCross χ u)) x‖ ≤ _
  rw [partialsSlice_add (cutoffMul_rule.smooth H.smooth hu) hc, Pi.add_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact cutoffMul_rule.point_on hr.le H.smooth H.outside hu l (fun a => K a / r^a) N
      (fun a _ => H.value a) hN x
  · refine unitCurlAdj_jet_point hr h₀ hr' le_rfl hv hs l (cutJetCost r K N 1) ?_ x
    intro b hb y
    exact cutoffCross_rule.point_on hr.le H.smooth H.outside hu b (fun a => K (a+1) / r^(a+1)) N
      (fun a _ => H.grad a) (fun c hc => hN c (hc.trans hb)) y

theorem CutJet.physical_point_on (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hr' : R/D < 1/2) (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length →
      ∀ x, flatDist x 0 ≤ R/D → ‖physicalPartial D b u x‖ ≤ N b.length)
    (x : Torus) :
    ‖physicalPartial D l (unitLocal (div_pos hR hD) χ u) x‖ ≤
      unitLocalCost R K curlTopFactor N l.length := by
  have he (b : List Axis) (hb : b.length ≤ l.length) (y : Torus) (hy : flatDist y 0 ≤ R/D) :
      ‖partialsSlice b u y‖ ≤ N b.length * (D^b.length*1) := by
    have h := hN b hb y hy
    rw [norm_physicalPartial_eq hD,inv_mul_le_iff₀ (by positivity)] at h
    rwa [mul_one,mul_comm]
  have h := H.point_on (div_pos hR hD) hr' hu l (fun b => N b * (D^b*1)) he x
  rw [unitLocalCost_rescale hD hR,mul_one,mul_comm] at h
  rwa [norm_physicalPartial_eq hD,inv_mul_le_iff₀ (by positivity)]

end Hexagon.Fourier
