module

public import Hexagon.GlobalCorrection
public import Hexagon.DampedEventual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
命题 3.4 的统一幂界。固定次数 k 的输入，势与速度的逐带上确界损失至多
k+44 次，逐带质量损失至多 k 次，合并导数质量损失至多 k+4 次。
误差汇总保留任意 θ < 2/25。常数独立于级数步数和最小波长。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive Chart MeasureTheory Filter Set Scale
open scoped Real ENNReal RealInnerProductSpace

/-- 前三项分别控制单带上确界、单带质量和总导数质量，末项是两个残差范数、
配对及平方能量的合并价格。 -/
def correctionPrices (L ℓ B ρ P Q K X Y Z R : ℝ) : Prop :=
  0 ≤ P ∧ P ≤ X ∧ Q ≤ Y ∧ Fintype.card (Bands L ℓ) * Q ≤ Z ∧ totalErrorPrice L ℓ B ρ P Q K ≤ R

variable {L B ρ P Q K X Y Z R a b : ℝ} {hL : 0 < L} {n : ℕ}
  {v : Velocity} {F M : ℝ → Residual} {V H E : Bands L (wavelength L n) → Velocity}

theorem WholeCorrection.estimates (h : WholeCorrection hL n B ρ P Q K a b v F M V H E)
    (hB : 0 < B) (hℓ : wavelength L n ≤ 1)
    (hp : correctionPrices L (wavelength L n) B ρ P Q K X Y Z R) (t : ℝ) :
    let z := totalVelocity L V t
    (∀ w : Bands L (wavelength L n),
      PotentialBounds L (wavelength L w) B X Y (V w t) ∧
      VelocityBounds L (wavelength L w) B X Y (physicalCurl L (V w t))) ∧
    (∀ x y, ‖z x‖ + ‖spatialGradient L z y‖ ≤
      (8/7+16/15) * X * τ B * ((wavelength L n)^4)⁻¹) ∧
    (∫ x, ‖spatialGradient L z x‖ ∂boxVolume L⁻¹) + physicalL1 L (physicalLaplace L z) ≤
      Z * √B ∧
    forceNorm (h.residual t) + stressNorm L (h.residual t) +
      ENNReal.ofReal |∫ x, ⟪v t x,z x⟫ ∂boxVolume L⁻¹| + ENNReal.ofReal (physicalEnergy L z) ≤
      ENNReal.ofReal R := by
  obtain ⟨hP,hX,hY,hZ,hR⟩ := hp
  have hd := h.zder hℓ hB hP t
  intro z
  refine ⟨fun w => ?_,fun x y => (hd.1 x y).trans ?_,hd.2.trans ?_,
    (h.zerr t).trans (ENNReal.ofReal_le_ofReal hR)⟩
  · have hw := wavelength_pos hL w
    have hm := (h.zall w t).1.mono hB hw hX hY
    exact ⟨hm,hm.curl hw⟩
  · have ht := τ_pos hB
    have hl := wavelength_pos hL n
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hX (by norm_num)) ht.le) (by positivity)
  · rw [bands_card hL, Nat.cast_add, Nat.cast_one] at hZ
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hZ (Real.sqrt_nonneg _)

variable (pace : Pace) {d T W θ ε p c C cE : ℝ}

theorem eventual_cutoff_feasible (hd : 0 < d) (hC : 0 < C) (hcE : 0 < cE)
    {J : ℝ} (hJ : 0 < J) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let b := pace.B N n
      let L := 1/pace.L d γ₁ N n
      let δ := pace.δ d γ₁ N (n+1)
      1 < b ∧ 1 ≤ L ∧ 1 ≤ C * Real.log b ∧ 0 < δ ∧ L * δ = b^(1-γ₁) ∧
      ∀ r, b^(-γ₂) ≤ r → J * τ b ≤ timeCap b L r C (timeFraction cE δ) := by
  have hg : ∀ᶠ b in atTop, 1 ≤ C * Real.log b := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/C))] with b h
    exact (div_le_iff₀' hC).mp h
  filter_upwards [pace.eventually_B (eventually_gt_atTop 1), pace.eventually_B hg,
    pace.eventually_B (eventually_ge_atTop d), pace.eventually_B (eventually_ge_atTop J),
    pace.eventually_B (eventually_ge_atTop (J/cE))] with N h₁ h₂ h₃ h₄ h₅
  intro n b L δ
  have hb := h₁ n
  have hL : 1 ≤ L := (one_le_div (pace.L_pos hd _ _ _)).mpr ((div_le_one (pace.B_pos _ _)).mpr
    ((pace.δ_le_start hd γ₁_pos.le N n).trans (h₃ n)))
  have hδ := pace.δ_pos hd γ₁ N (n+1)
  have he : L * δ = b^(1-γ₁) := by
    simpa only [L,δ,b,one_div] using period_mul_next pace hd γ₁ N n
  refine ⟨hb,hL,h₂ n,hδ,he,fun r hr => ?_⟩
  rw [← le_div_iff₀ (τ_pos (zero_lt_one.trans hb))]
  refine le_trans (le_min ?_ ?_) (spacing_timeCap hb hL hr hδ hcE hC he)
  · have hpow : b ≤ b^(2-2*γ₂) := Real.self_le_rpow_of_one_le hb.le (by norm_num [γ₂])
    exact (h₄ n).trans (hpow.trans (le_mul_of_one_le_left (hJ.le.trans ((h₄ n).trans hpow)) (h₂ n)))
  · exact ((div_le_iff₀' hcE).mp (h₅ n)).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hb.le (by norm_num)) hcE.le)

/-- 在同一 N 以后，所有步数、允许的末波长及给定次数内的输入同时可用两种界。
取 θ = 7/100 即公开指数，距 2/25 尚有 1/100。 -/
theorem eventual_proposition_3_4_prices (hT : 0 ≤ T) (hd : 0 < d)
    (hθ : θ < 2/25) (hε : 0 < ε) (hρ : 0 < ρ) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hC : 0 ≤ C) (cE : ℝ) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ A U : ℝ,
      let b := pace.B N n
      let D := gridSelection pace T d γ₁ N n ℓ
      let L := 1/pace.L d γ₁ N n
      let X := topScale T d γ₁ W p hc * m N n ^ (k+44)
      let Y := oneScale W hc * m N n ^ k
      let Z := derivativeScale T d γ₁ W hc * m N n ^ (k+4)
      let P := fun T₀ => potentialTop D A p hc T₀ U
      let Q := potentialOne b γ₂ A hc U
      let K := fun T₀ H J => errorConstant U H J (longConstant b D A p hc T₀ ρ)
      let H := prefixOneConstant b γ₂ A (cutoffVariation/2) hc 3
      let J := cutoffHigh b D A p hc C cE
      b ^ (-γ₂) ≤ ℓ → 0 ≤ A → 0 ≤ U → A+U ≤ W * m N n ^ k →
        correctionPrices L ℓ b ρ (P none) Q (K none 0 0) X Y Z (ε * b^(-θ)) ∧
        correctionPrices L ℓ b ρ (P (some 1)) Q (K (some 1) H J) X Y Z (ε * b^(-θ)) := by
  let H₀ := prefixOneConstant 1 γ₂ 1 (cutoffVariation/2) hc 3
  let J₀ := cutoffFactor p hc C cE
  have hv := div_nonneg cutoffVariation_nonneg zero_le_two
  have hH : 0 ≤ H₀ := prefixOneConstant_nonneg zero_lt_one zero_le_one hv hc₀ hc _ _
  have hJ : 0 ≤ J₀ := cutoffFactor_nonneg hp hc hC cE
  filter_upwards [eventual_publicError (pace := pace) hT hd γ₁_pos.le (sub_pos.mpr hθ)
      hε hρ.le hW hp hc₀ hc hH hJ k 3,
    eventual_time_coefficients (pace := pace) hT hd γ₁_pos.le hW hp hc₀ hc k] with N herr hcoeff
  intro n ℓ A U b D L X Y Z P Q K H J hℓ hA hU hWU
  have hb := pace.B_pos N n
  have hm := m_nonneg N n
  have hD : 4 ≤ D := (selectionP_bounds hb.le (one_div_pos.mpr (pace.L_pos hd γ₁ N n))
    ((Real.rpow_pos_of_pos hb _).trans_le hℓ) _).1
  have hlog : 0 ≤ Real.log D := zero_le_one.trans (log_ge_one hD)
  have aux (T₀ : Option ℝ) (H' J' : ℝ) (h₀ : 0 ≤ H') (h₁ : H' ≤ H₀ * A)
      (h₂ : J' ≤ J₀ * m N n ^ 3 * A * Real.log D ^ 11) :
      correctionPrices L ℓ b ρ (P T₀) Q (K T₀ H' J') X Y Z (ε * b^(-θ)) := by
    obtain ⟨ht,ho,hg⟩ := hcoeff n ℓ A U T₀ hℓ hA hU hWU
    have he := herr n ℓ A U H' J' T₀ hℓ hA hU hWU h₁ h₂
    have hP := potentialTop_nonneg D hA hp hc T₀ hU
    have hQ := potentialOne_nonneg hb γ₂ hA hc₀ hc hU
    have hK := errorConstant_nonneg hU h₀
      (longConstant_nonneg (pace.B_ge_one N n) hA hp hc₀ hc hρ D T₀) J'
    refine ⟨hP,ht,ho,hg,?_⟩
    have h := totalErrorPrice_margin (pace.B_ge_one N n) hℓ hρ.le hP hQ hK he
    rwa [show 2/25 - θ - 2/25 = -θ by ring] at h
  refine ⟨aux none 0 0 le_rfl (by positivity) (by positivity),
    aux (some 1) H J (prefixOneConstant_nonneg hb hA hv hc₀ hc _ _)
      (prefixOne_log (pace.B_ge_one N n) hA hv hc) ?_⟩
  refine (cutoffHigh_log (pace.B_ge_one N n) hD hA hp hc hC cE).trans ?_
  refine (mul_le_mul_of_nonneg_left (pace.log_B_le N n)
    (mul_nonneg (mul_nonneg hJ hA) (pow_nonneg hlog _))).trans_eq ?_
  ring

/-- 不指定网格或步长公式时，只需给定 log D 的上界与各输入的实际次数。
r 只进入截时误差的一次项。无截断可取 r = 0，J = H = 0。 -/
theorem correctionPrices_of_log {ℓ D p c S W A U H J M N x : ℝ} {k r : ℕ}
    (hℓ : B ^ (-γ₂) ≤ ℓ) (hr : L/ℓ ≤ D^2) (hD : 4 ≤ D)
    (hx : 1 ≤ x) (hB : 1 ≤ B) (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hlog : Real.log D ≤ S * x^4) (hWU : A+U ≤ W * x^k)
    (hm : 0 ≤ M) (hM : M ≤ H*A) (hN : N ≤ J * x^r * A * Real.log D ^ 11) (T₀ : Option ℝ) :
    let P := potentialTop D A p hc T₀ U
    let Q := potentialOne B γ₂ A hc U
    let K := errorConstant U M N (longConstant B D A p hc T₀ ρ)
    correctionPrices L ℓ B ρ P Q K
      (topFactor p hc * W * S^11 * x^(k+44)) (oneScale W hc * x^k)
      (4 / Real.log 2 * S * oneScale W hc * x^(k+4))
      ((quadraticFactor S W p hc * x^(2*k+44) +
        linearFactor S W p hc ρ H J * x^(r+k+48)) * B^(-(2/25 : ℝ))) := by
  intro P Q K
  have hb := zero_lt_one.trans_le hB
  have hl := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  have hn := zero_le_one.trans hx
  have hp₀ := potentialTop_nonneg D hA hp hc T₀ hU
  have hq₀ := potentialOne_nonneg hb γ₂ hA hc₀ hc hU
  have hk := errorConstant_nonneg hU hm (longConstant_nonneg hB hA hp hc₀ hc hρ D T₀) N
  have hl₀ : 0 ≤ Real.log D := zero_le_one.trans (log_ge_one hD)
  have ht := topFactor_nonneg p hc
  have hq : Q ≤ oneScale W hc * x^k :=
    (potentialOne_log hB hA hU hc).trans
      ((mul_le_mul_of_nonneg_left hWU (oneFactor_nonneg hc)).trans_eq (by rw [oneScale,mul_assoc]))
  refine ⟨hp₀,?_,hq,?_,?_⟩
  · refine (potentialTop_log hD hA hU hp hc T₀).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hWU ht)
        (pow_le_pow_left₀ hl₀ hlog 11) (by positivity) (by positivity)).trans_eq ?_)
    rw [mul_pow,← pow_mul]
    ring
  · have he := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hi := (log_band_count hl hr hD).trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    refine (mul_le_mul hi hq hq₀ (le_trans (Nat.cast_nonneg _) hi)).trans_eq ?_
    ring
  · exact (totalErrorPrice_public hB hℓ hρ.le hp₀ hq₀ hk L).trans
      (mul_le_mul_of_nonneg_right (publicError_polynomial hl hr hD hx hB hρ.le hA hU hW hp
        hc₀ hc hH hJ hlog hWU hM hN T₀) (by positivity))

end Hexagon.Damped
