module

public import CriticalNS.Vortex.CompactInverse

/-!
局域对称散度逆的实际解。第一次线段积分逐行使用，随后作群平均以消去
非对角均值。第二次仅对斜对称部分使用。最终散度在投影前即逐点等于输入。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart

variable {D b r : ℝ} {u : Slice}

def compactRows (D : ℝ) (hr : 0 < r) (u : Slice) : TensorField :=
  averagedRows D (segmentInverse hr) u

def compactSkew (D : ℝ) (hr : 0 < r) (u : Slice) : Tensor3 :=
  skewPotential (segmentInverse hr) (compactRows D hr u)

def compactCorrection (D : ℝ) (hr : 0 < r) (u : Slice) : TensorField :=
  correctedStress (compactRows D hr u) (compactSkew D hr u)

theorem component_outside (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (i : Axis) (x : Torus) (hx : b < flatDist x 0) : u x i = 0 := by
  rw [hs x hx, PiLp.zero_apply]

theorem rowInverse_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (i : Axis) :
    SmoothSlice (segmentInverse hr (fun x => u x i)) :=
  segmentInverse_smooth hr h₀ hb (hu i) (component_outside hs i)

theorem compactRows_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothTensor (compactRows D hr u) :=
  smooth_averagedRows D (rowInverse_smooth hr h₀ hb hu hs)

theorem compactRows_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ∀ x, b < flatDist x 0 → ∀ i j, compactRows D hr u i j x = 0 :=
  averagedRows_outside D (fun i => segmentInverse_outside hr h₀ hb (component_outside hs i))

theorem compactRows_equivariant (D : ℝ) (hr : 0 < r) (u : Slice) :
    EquivariantTensor (compactRows D hr u) := tensorAverage_equivariant _

theorem compactRows_div (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u) :
    D⁻¹ • tensorDiv (compactRows D hr u) = u :=
  averagedRows_div hD he (rowInverse_smooth hr h₀ hb hu hs)
    (fun i => segmentInverse_div hr h₀ hb (hu i) (component_outside hs i)
      (equivariant_component_mean_zero hu.integrable he i))

theorem compactSkew_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothTensor3 (compactSkew D hr u) :=
  smooth_skewPotential fun i j => segmentInverse_smooth hr h₀ hb
    (smooth_skewEntry (compactRows_smooth D hr h₀ hb hu hs) i j)
    (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j)

theorem compactSkew_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ∀ x, b < flatDist x 0 → ∀ i j k, compactSkew D hr u i j k x = 0 :=
  skewPotential_outside (fun i j => segmentInverse_outside hr h₀ hb
    (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j))

theorem compactSkew_antisymmetric (D : ℝ) (hr : 0 < r) (u : Slice) (i j k : Axis) :
    compactSkew D hr u i j k = -compactSkew D hr u j i k :=
  skewPotential_antisymmetric (segmentInverse_neg hr) _ i j k

theorem compactSkew_div (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (i j : Axis) :
    thirdDiv (compactSkew D hr u) i j = skewEntry (compactRows D hr u) i j := by
  have hm := compactRows_smooth D hr h₀ hb hu hs
  exact skewPotential_div (T := segmentInverse hr)
    (fun i j => segmentInverse_div hr h₀ hb (smooth_skewEntry hm i j)
      (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j)
      ((compactRows_equivariant D hr u).skewEntry_zero hm i j)) i j

theorem compactCorrection_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothTensor (compactCorrection D hr u) :=
  smooth_correctedStress (compactRows_smooth D hr h₀ hb hu hs)
    (compactSkew_smooth D hr h₀ hb hu hs)

theorem compactCorrection_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ∀ x, b < flatDist x 0 → ∀ i j, compactCorrection D hr u i j x = 0 :=
  correctedStress_outside (compactRows_outside D hr h₀ hb hs)
    (compactSkew_outside D hr h₀ hb hs)

theorem compactCorrection_symmetric (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ∀ x i j, compactCorrection D hr u i j x = compactCorrection D hr u j i x :=
  correctedStress_symmetric (compactSkew_smooth D hr h₀ hb hu hs)
    (compactSkew_antisymmetric D hr u) (compactSkew_div D hr h₀ hb hu hs)

theorem compactCorrection_div (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u) :
    D⁻¹ • tensorDiv (compactCorrection D hr u) = u := by
  rw [compactCorrection, correctedStress_div (compactRows_smooth D hr h₀ hb hu hs)
    (compactSkew_smooth D hr h₀ hb hu hs) (compactSkew_antisymmetric D hr u),
    compactRows_div hD hr h₀ hb hu hs he]

theorem compactCorrection_residual (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u) :
    stressResidual D (compactCorrection_smooth D hr h₀ hb hu hs) =
      forceAction (boxVolume D⁻¹) u (smooth_integrable_finite hu) := by
  ext φ
  rw [stressResidual_apply]
  have ht (x : Torus) : D⁻¹ • tensorDiv (compactCorrection D hr u) x = u x :=
    congrFun (compactCorrection_div hD hr h₀ hb hu hs he) x
  simp_rw [ht]
  rfl

end CriticalNS.Fourier
