module

public import CriticalNS.Correction.CutLeibniz
public import CriticalNS.Correction.UnitCurlJet
public import CriticalNS.Correction.LayerCutJet
import Mathlib.Tactic.Linarith

/-! 局域化算子的两端估计。先保留每个乘法、叉积和线段项各自的微分尺度。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open Set MeasureTheory Bogovskii Chart

variable {χ : Torus → ℝ} {u : Slice} {r : ℝ} {K : ℕ → ℝ}

/-- m = 0 为截断乘法，m = 1 为梯度叉积。 -/
def cutJetCost (r : ℝ) (K N : ℕ → ℝ) (m k : ℕ) :=
  leibnizSum k fun a b => K (a+m) / r^(a+m) * N b

def unitLocalCost (r : ℝ) (K C N : ℕ → ℝ) (k : ℕ) :=
  cutJetCost r K N 0 k + curlJetCost r C (cutJetCost r K N 1) k

theorem CutJet.smooth_local (H : CutJet r K χ) (hr : 0 < r) (hr' : r < 1/2)
    (hu : SmoothSlice u) : SmoothSlice (unitLocal hr χ u) :=
  unitLocal_smooth hr (by linarith) hr' H.smooth H.outside hu

theorem CutJet.point (H : CutJet r K χ) (hr : 0 < r) (hr' : r < 1/2)
    (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length → ∀ x, ‖partialsSlice b u x‖ ≤ N b.length)
    (x : Torus) :
    ‖partialsSlice l (unitLocal hr χ u) x‖ ≤ unitLocalCost r K curlTopFactor N l.length := by
  have h₀ : r/16 ≤ r := by linarith
  have hv := cutoffCross_smooth H.smooth hu
  have hs := cutoffCross_outside H.outside u
  have hc := unitCurlAdj_smooth hr h₀ hr' hv hs
  change ‖partialsSlice l (cutoffMul χ u + unitCurlAdj hr (cutoffCross χ u)) x‖ ≤ _
  rw [Damped.partialsSlice_add (cutoffMul_rule.smooth H.smooth hu) hc, Pi.add_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact cutoffMul_rule.point H.smooth hu l (fun a => K a / r^a) N
      (fun a _ => H.value a) hN x
  · refine unitCurlAdj_jet_point hr h₀ hr' le_rfl hv hs l (cutJetCost r K N 1) ?_ x
    intro b hb y
    exact cutoffCross_rule.point H.smooth hu b (fun a => K (a+1) / r^(a+1)) N
      (fun a _ => H.grad a) (fun c hc => hN c (hc.trans hb)) y

theorem CutJet.mass (H : CutJet r K χ) (hr : 0 < r) (hr' : r < 1/2)
    (hu : SmoothSlice u) (l : List Axis) (N : ℕ → ℝ)
    (hN : ∀ b : List Axis, b.length ≤ l.length →
      (∫ x in {x | flatDist x 0 ≤ r}, ‖partialsSlice b u x‖ ∂dx) ≤ N b.length) :
    sliceMass l (unitLocal hr χ u) ≤ unitLocalCost r K curlMassFactor N l.length := by
  have h₀ : r/16 ≤ r := by linarith
  have hv := cutoffCross_smooth H.smooth hu
  have hs := cutoffCross_outside H.outside u
  have hc := unitCurlAdj_smooth hr h₀ hr' hv hs
  have hm := cutoffMul_rule.smooth H.smooth hu
  have hmi := (smooth_partialsSlice hm l).integrable
  have hci := (smooth_partialsSlice hc l).integrable
  have ha : sliceMass l (unitLocal hr χ u) ≤
      sliceMass l (cutoffMul χ u) + sliceMass l (unitCurlAdj hr (cutoffCross χ u)) := by
    change sliceMass l (cutoffMul χ u + unitCurlAdj hr (cutoffCross χ u)) ≤ _
    simp only [sliceMass,Damped.partialsSlice_add hm hc,Pi.add_apply]
    rw [← integral_add hmi.norm hci.norm]
    exact integral_mono (hmi.add hci).norm (hmi.norm.add hci.norm) (fun _ => norm_add_le _ _)
  refine ha.trans (add_le_add ?_ ?_)
  · exact cutoffMul_rule.mass H.smooth H.outside hu l (fun a => K a / r^a) N
      (fun a _ => H.value a) hN
  · refine unitCurlAdj_jet_mass hr h₀ hr' le_rfl hv hs l (cutJetCost r K N 1) ?_
    intro b hb
    exact cutoffCross_rule.mass H.smooth H.outside hu b (fun a => K (a+1) / r^(a+1)) N
      (fun a _ => H.grad a) (fun c hc => hN c (hc.trans hb))

end CriticalNS.Fourier
