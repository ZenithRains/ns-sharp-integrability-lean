module

public import CriticalNS.Correction.CellMisfitScale
public import CriticalNS.Correction.PositionGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
总波长截断与起点用的第一频带可在选择任何时间胞之前固定。
同一主概率对所有脉冲时长有效。原力为零时取空选项。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped Radial ChoiceSpace CriticalNS.Scheme Filter
open scoped Real ENNReal Topology

variable {d g γ p q D d₀ s R ρ P S ε : ℝ} {N n k j : ℕ} {G : Residual}

/-- 在全部正格宽上同时满足误差预算的一个概率分布。 -/
def CellLaw (n k : ℕ) (D γ d₀ R : ℝ) (G : Residual) (P S : ℝ) : Prop :=
  ∃ μ : Measure (Primary (Fin (k+1))), ∃ _ : IsProbabilityMeasure μ,
    (∀ o ∈ (optionLaw μ).support, D * flatDist (anchor o.1) 0 ≤ layer n R 7) ∧
    (G = 0 → μ = Measure.dirac blank) ∧
    ∀ τ : ℝ, 0 < τ →
      let A := cellMisfit D γ d₀ τ G μ
      EquivariantResidual A ∧ forceNorm A ≤ ENNReal.ofReal P ∧ stressNorm D A ≤ ENNReal.ofReal S

theorem CellLaw.mono {P' S' : ℝ} (h : CellLaw n k D γ d₀ R G P S) (hp : P ≤ P') (hs : S ≤ S') :
    CellLaw n k D γ d₀ R G P' S' := by
  obtain ⟨μ,hμ,hx,hz,hm⟩ := h
  refine ⟨μ,hμ,hx,hz,?_⟩
  intro τ hτ
  obtain ⟨he,hf,ht⟩ := hm τ hτ
  exact ⟨he,hf.trans (ENNReal.ofReal_le_ofReal hp),ht.trans (ENNReal.ofReal_le_ofReal hs)⟩

theorem cell_misfit_polynomial {A : ℝ} {l : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hD : R ≤ D/40)
    (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hscale : wavelength d₀ l = wavelength D k)
    (hsmall : wavelength D k ≤ 1) (hloss : lossRate d₀ (zeta n*R) ≤ wavelength D k)
    (hg : 0 < γ) (hk : (k:ℝ)+1 ≤ A * Scale.m N n ^ 4)
    (hocc : positionBudget γ (layerPatchCost n k R 2 4 * ρ) l ≤ 1)
    (hs : s ≤ layer n R 2 / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ) :
    let C := cellScale A * Scale.m N n ^ 20 * ρ
    CellLaw n l D γ d₀ R G C (C * wavelength D k) := by
  have h := cell_misfit_budget n k hR hD h₀ h₂ hscale hg hs ha he hρ hf ht le_rfl hocc
  obtain ⟨hp,hq⟩ := cellBounds_depth hN hR hρ hk
    (wavelength_pos (by linarith : 0 < D) k).le hsmall hloss
  exact CellLaw.mono h hp hq

/-- 任意满足底波长限制的深度，都可在所有时间胞上复用。
p 给半径下界，q 给波长下界。第十一阶尾项要求 q < 11p。 -/
theorem eventual_cell_misfit_uniform (hd : 0 < d) (hg : 0 ≤ g) (hγ : 0 < γ)
    (hq : 0 < q) (hp : q < 11*p) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let D := 1 / Scale.L d g N n
      let r := Scale.ρ N n
      let C := cellScale (Scale.depthCost d g q) * Scale.m N n ^ 20 * r
      Scale.η (Scale.B N n) q ≤ wavelength D k → wavelength D k ≤ 1 →
      ∀ d₀ : ℝ, 1 ≤ d₀ → d₀ < 2 → ∀ l ≤ k, wavelength d₀ l = wavelength D k →
      ∀ R : ℝ, Scale.B N n ^ p ≤ R → R ≤ D/40 →
      ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
        stressNorm D G ≤ ENNReal.ofReal r →
      ∀ s ≤ layer n R 2 / D,
        (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
        CellLaw n l D γ d₀ R G C (C * wavelength D k) := by
  have hp₀ : 0 < p := by linarith
  filter_upwards [eventually_ge_atTop (1:ℕ), Scale.eventually_m (eventually_ge_atTop (1:ℝ)),
    eventual_layer_budget (Scale.depthCost d g q) hγ zero_lt_one zero_lt_one,
    eventual_lossRate zero_lt_one hp (by linarith : q < 12*p)] with N hN hm he htail
  intro n k
  dsimp only
  intro hscale hsmall d₀ h₀ h₂ l hl heq R hr hD G hG hf ht s hs ha
  have hR := (Real.one_le_rpow (Scale.B_ge_one N n) hp₀.le).trans hr
  have hk := Scale.depth_le hd hg hq.le (hm n) hscale
  have hloss := (htail n d₀ R (zero_le_one.trans h₀) h₂.le (by simpa only [one_mul] using hr)).trans hscale
  exact cell_misfit_polynomial hN hR hD h₀ h₂ heq hsmall hloss hγ hk
    ((he n k hk R hR).2 l hl).le hs ha hG (Scale.ρ_pos N n).le hf ht

theorem eventual_cell_misfit (hd : 0 < d) (hg : 0 ≤ g) (hγ : 0 < γ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let D := 1 / Scale.L d g N n
      let r := Scale.ρ N n
      let a := Scale.η (Scale.B N n) Scale.γ₂
      let A := Scale.depthCost d g Scale.γ₂
      let C := cellScale A * Scale.m N n ^ 20 * r
      ∃ k j : ℕ, j ≤ k ∧ (k:ℝ)+1 ≤ A * Scale.m N n ^ 4 ∧
        a ≤ wavelength D k ∧ wavelength D k < 2*a ∧
        1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k-j) = wavelength D k ∧
        ∀ R : ℝ, Scale.B N n ^ (19/20:ℝ) ≤ R → R ≤ D/40 →
        ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
          stressNorm D G ≤ ENNReal.ofReal r →
        ∀ s ≤ layer n R 2 / D,
          (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
          CellLaw n (k-j) D γ (wavelength D j) R G C (C * wavelength D k) := by
  have hq := Scale.γ₁_pos.trans Scale.γ₁_lt_γ₂
  filter_upwards [eventual_cell_misfit_uniform hd hg hγ hq
    (by linarith [Scale.γ₂_lt_one_twentieth] : Scale.γ₂ < 11 * (19 / 20 : ℝ)),
    Scale.eventual_depth hd hg hq.le, Scale.eventually_η_small hq,
    Scale.eventually_B (eventually_ge_atTop d)] with N he hdepth hη hB
  intro n
  let D := 1 / Scale.L d g N n
  have hD : 1 ≤ D := (one_le_div (Scale.L_pos hd g N n)).mpr
    ((div_le_one (Scale.B_pos N n)).mpr ((Scale.δ_le_start hd hg N n).trans (hB n)))
  obtain ⟨k,hl,hu,hk⟩ := hdepth n
  have ht : wavelength D k ≤ 1 := hu.le.trans (by linarith [hη n])
  obtain ⟨j,hj,h₀,h₂,heq,_⟩ := position_depth hD ht
  exact ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,
    he n k hl ht _ h₀ h₂ (k-j) (Nat.sub_le k j) heq⟩

theorem eventual_cell_misfit_small (hd : 0 < d) (hg : 0 ≤ g) (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let D := 1 / Scale.L d g N n
      let r := Scale.ρ N n
      let a := Scale.η (Scale.B N n) Scale.γ₂
      let A := Scale.depthCost d g Scale.γ₂
      ∃ k j : ℕ, j ≤ k ∧ (k:ℝ)+1 ≤ A * Scale.m N n ^ 4 ∧
        a ≤ wavelength D k ∧ wavelength D k < 2*a ∧
        1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k-j) = wavelength D k ∧
        ∀ R : ℝ, Scale.B N n ^ (19/20:ℝ) ≤ R → R ≤ D/40 →
        ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
          stressNorm D G ≤ ENNReal.ofReal r →
        ∀ s ≤ layer n R 2 / D,
          (∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ) →
          CellLaw n (k-j) D γ (wavelength D j) R G ε (ε * wavelength D k) := by
  filter_upwards [eventual_cell_misfit hd hg hγ,
    Scale.polynomial_ρ_small (cellScale (Scale.depthCost d g Scale.γ₂)) 20 hε] with N he hsmall
  intro n
  obtain ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,hm⟩ := he n
  refine ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,?_⟩
  intro R hr hD G hG hf ht s hs ha
  have h := (hsmall n).le
  exact (hm R hr hD G hG hf ht s hs ha).mono h
    (mul_le_mul_of_nonneg_right h (wavelength_pos (one_div_pos.mpr (Scale.L_pos hd g N n)) k).le)

end CriticalNS.Fourier
