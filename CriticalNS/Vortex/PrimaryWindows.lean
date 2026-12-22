module

public import CriticalNS.Foundation.VectorCalculus
public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.DampedHeat
public import CriticalNS.Vortex.ImpulsePaths
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.ResidualRotation
public import CriticalNS.Vortex.TransportCommutator
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primary Window Budgets, Finite Option Spaces, and Bogovskii Leibniz Rules

Monograph chapter `CriticalNS.Vortex.PrimaryWindows` consolidating 11 topological layer sections.
-/

public section
noncomputable section

section Shard_DampedPrefixNorm

/-!
# Physical Integral Estimates for Two-Time Prefixes

The heat terminal time t need not lie in the transport window. Both the spacing
and heat decay rate are kept as independent parameters, and if the time weight
vanishes where the heat age is below D, the exponential retains the cutoff gain.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

/-! Three inputs for the physical old velocity on the transport window, independent of frequency bands and the heat terminal time. -/
structure TransportOn (v : Velocity) (a b : ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)
  smooth : ∀ r ∈ Icc a b, SmoothSlice (v r)
  div : ∀ r ∈ Icc a b, divergenceX (v r) = 0

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ}
  {Y : ι → ℝ → Slice} {L d r₀ a b σ t A W τ rate D : ℝ} {k : ℕ} {v : Velocity}

/-- Partial prefixes may be empty; atomwise estimates need only be verified on the active prefix. -/
private theorem TransportOn.prefix_one (hv : TransportOn v a b) (hL : 0 < L)
    (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6) (hσ : σ ∈ Icc a b)
    (hs : ∀ j ∈ I, s j ≤ σ → s j ∈ Icc a b)
    (hτ : 0 < τ) (hsp : Spaced I s τ) (hrate : 0 < rate)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hw : ∀ j ∈ I, s j ≤ σ → |ω j t| ≤ W)
    (hD : ∀ j ∈ I, s j ≤ σ → ω j t ≠ 0 → D ≤ t - s j)
    (hY : ∀ j ∈ I, s j ≤ σ → SmoothSlice (Y j t))
    (hb : ∀ j ∈ I, s j ≤ σ → sliceNorm L d k 1 (Y j t) ≤
      ENNReal.ofReal (A * (τ * Real.exp (-(rate * (t-s j)))))) :
    SmoothSlice (prefixSolution L r₀ v a b I s ω Y σ t) ∧
    sliceNorm L d k 1 (prefixSolution L r₀ v a b I s ω Y σ t) ≤
      ENNReal.ofReal ((normCost k).toReal * A * W * (τ + rate⁻¹) *
        Real.exp (-(rate * max (t-σ) D))) := by
  let J := I.filter (fun j => s j ≤ σ)
  let Z (j : ι) := solution L (retained L r₀) (wavelength L) v a b σ (s j) (Y j t)
  let F (j : ι) := |ω j t| * (τ * Real.exp (-(rate * (t-s j))))
  have hf (j : ι) : 0 ≤ F j := by unfold F; positivity
  have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
  have htr (j : ι) (hj : j ∈ J) :
      SmoothSlice (Z j) ∧ sliceNorm L d k 1 (Z j) ≤ normCost k * sliceNorm L d k 1 (Y j t) := by
    obtain ⟨hi, hjσ⟩ := Finset.mem_filter.mp hj
    exact sliceNorm_solution hL hd hr hv.continuous hv.smooth hv.div
      (hs j hi hjσ) hσ hjσ hk le_rfl (hY j hi hjσ)
  have hz (j : ι) (hj : j ∈ J) := (htr j hj).1.smul (ω j t)
  have hz' := smoothSlice_sum J hz
  refine ⟨smooth_negative hz', ?_⟩
  rw [prefixSolution, sliceNorm_neg _ _ _ _ hz']
  refine (sliceNorm_sum_of_bounds L d k le_rfl
    (A := fun j => (normCost k).toReal * A * F j) hz
    (fun j _ => mul_nonneg (mul_nonneg hn hA) (hf j)) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro j hj
    obtain ⟨hi, hjσ⟩ := Finset.mem_filter.mp hj
    rw [sliceNorm_smul _ _ _ _ (htr j hj).1]
    refine (mul_le_mul_right ((htr j hj).2.trans
      (mul_le_mul_right (hb j hi hjσ) _)) _).trans_eq ?_
    unfold F
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (mul_nonneg hn hA),
      ENNReal.ofReal_mul hn, ENNReal.ofReal_toReal (normCost_finite k),
      ENNReal.ofReal_mul (abs_nonneg _)]
    ac_rfl
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (hsp.weighted_prefix (ω := fun j => ω j t) hτ hrate hW hw hD)
      (mul_nonneg hn hA)).trans_eq ?_
    ring

variable {c ν : ℝ}

/-- Controlling measures need not be chosen uniformly across atoms. Here the
argument of Y is the heat terminal time, s is the atom's starting time, and R is
the respective total-variation upper bound for the force and stress. -/
@[expose] def HeatImpulse (L d ν s R : ℝ) (Y : ℝ → Slice) : Prop :=
  ∃ (μ η : Measure Torus) (G : Slice) (M : TensorField),
    SFinite μ ∧ SFinite η ∧ Integrable G μ ∧ Integrable (tensorValue M) η ∧
    physicalPotential L d ν μ G = physicalStressPotential L d ν η M ∧
    (∫ x, ‖G x‖ ∂μ) ≤ R ∧ tensorMass η M ≤ R ∧
    Y = fun t => physicalPotential L d ν μ G (t-s)

@[expose] def impulseConstant (hc : c < 1/4) (k : ℕ) := (heat_impulse_bounds hc k).choose

theorem impulseConstant_pos (hc : c < 1/4) (k : ℕ) : 0 < impulseConstant hc k :=
  (heat_impulse_bounds hc k).choose_spec.1

theorem HeatImpulse.bounds {s : ℝ} {Y : ℝ → Slice}
    (h : HeatImpulse L d ν s (A*τ) Y) (hc : c < 1/4) (k : ℕ)
    (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ ν*(t-s)) :
    SmoothSlice (Y t) ∧
    sliceNorm L d k 1 (Y t) ≤
      ENNReal.ofReal (impulseConstant hc k * A * d * sigma d *
        (τ * Real.exp (-(c / bandTime d ν * (t-s))))) ∧
    sliceNorm L d k ∞ (Y t) ≤
      ENNReal.ofReal (impulseConstant hc k * A / d^2 * sigma d *
        (τ * Real.exp (-(c / bandTime d ν * (t-s))))) := by
  obtain ⟨μ, η, G, M, _, _, hG, hM, he, hG', hM', rfl⟩ := h
  rw [bandTime, div_eq_mul_inv c, inv_div]
  exact ⟨smooth_physicalPotential hd hL _ _ hG,
    (heat_impulse_bounds hc k).choose_spec.2 hd hL ht hG hM he hG' hM'⟩

theorem bandTime_pos (hd : 0 < d) (hν : 0 < ν) : 0 < bandTime d ν :=
  div_pos (pow_pos hd _) hν

/-- For arbitrary pulse spacing, the exact discrete remainder at the L¹ endpoint for a signed prefix is τ + T₀/c. -/
private theorem TransportOn.prefix_heat_one (hv : TransportOn v a b) (hL : 0 < L)
    (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6) (hσ : σ ∈ Icc a b) (ht : σ ≤ t)
    (hs : ∀ j ∈ I, s j ≤ σ → s j ∈ Icc a b)
    (hτ : 0 < τ) (hsp : Spaced I s τ) (hc : 0 < c) (hc' : c < 1/4) (hν : 0 < ν)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hw : ∀ j ∈ I, s j ≤ σ → |ω j t| ≤ W)
    (hD : ∀ j ∈ I, s j ≤ σ → ω j t ≠ 0 → D ≤ t - s j)
    (hY : ∀ j ∈ I, s j ≤ σ → HeatImpulse L d ν (s j) (A*τ) (Y j)) :
    SmoothSlice (prefixSolution L r₀ v a b I s ω Y σ t) ∧
    sliceNorm L d k 1 (prefixSolution L r₀ v a b I s ω Y σ t) ≤
      ENNReal.ofReal ((normCost k).toReal * (impulseConstant hc' k * A * d * sigma d) * W *
        (τ + bandTime d ν / c) * Real.exp (-(c / bandTime d ν * max (t-σ) D))) := by
  have h (j : ι) (hj : j ∈ I) (hjσ : s j ≤ σ) := (hY j hj hjσ).bounds hc' k hd hL
    (mul_nonneg hν.le (sub_nonneg.mpr (hjσ.trans ht)))
  rw [← inv_div c]
  exact hv.prefix_one hL hd hr hk hσ hs hτ hsp (div_pos hc (bandTime_pos hd hν))
    (mul_nonneg (mul_nonneg (mul_nonneg (impulseConstant_pos hc' k).le hA) hd.le)
      (sigma_pos hd).le) hW hw hD (fun j hj hσ => (h j hj hσ).1)
      (fun j hj hσ => (h j hj hσ).2.1)


variable {B γ : ℝ}

private theorem bandTime_scale (B d : ℝ) : bandTime d (√B)⁻¹ = √B * d^2 := by
  rw [bandTime, div_inv_eq_mul, mul_comm]

private theorem spacing_heat_ratio (hB : 0 < B) (hd : 0 < d) :
    Scale.τ B / bandTime d (√B)⁻¹ = (B ^ 2)⁻¹ / d^2 := by
  rw [Scale.τ, bandTime_scale]
  have hs := Real.sqrt_pos.mpr hB
  field_simp
  rw [Real.sq_sqrt hB.le]

/-- Exact power margin away from the heat time, with γ freely selectable. -/
private theorem spacing_heat_margin (hB : 0 < B) (hd : B ^ (-γ) ≤ d) :
    Scale.τ B / bandTime d (√B)⁻¹ ≤ B ^ (2*γ - 2) := by
  have h := Real.rpow_pos_of_pos hB (-γ)
  rw [spacing_heat_ratio hB (h.trans_le hd)]
  refine (div_le_div_of_nonneg_left (by positivity) (pow_pos h _)
    (pow_le_pow_left₀ h.le hd 2)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hB.le, div_eq_mul_inv, ← Real.rpow_neg hB.le,
    Real.rpow_sub hB, Real.rpow_ofNat]
  norm_num
  rw [mul_comm, div_eq_mul_inv]
  ring_nf

private theorem spacing_le_bandTime (hB : 1 ≤ B) (hγ : γ ≤ 1) (hd : B ^ (-γ) ≤ d) :
    Scale.τ B ≤ bandTime d (√B)⁻¹ := by
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hd' := (Real.rpow_pos_of_pos hB' _).trans_le hd
  exact (div_le_one (bandTime_pos hd' (by positivity))).mp
    ((spacing_heat_margin hB' hd).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hB (by linarith)))

/-- Integral endpoint after setting ν = 1/√B, retaining the actual power of
the sampling spacing; under the standard parameter γ = 1/100, the discrete
additive term is B^(−99/50). -/
theorem TransportOn.prefix_Aone (hv : TransportOn v a b) (hL : 0 < L)
    (hB : 0 < B) (hd : B ^ (-γ) ≤ d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hs : ∀ j ∈ I, s j ≤ σ → s j ∈ Icc a b)
    (hsp : Spaced I s (Scale.τ B)) (hc : 0 < c) (hc' : c < 1/4)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hw : ∀ j ∈ I, s j ≤ σ → |ω j t| ≤ W)
    (hY : ∀ j ∈ I, s j ≤ σ → HeatImpulse L d (√B)⁻¹ (s j) (A * Scale.τ B) (Y j)) :
    SmoothSlice (prefixSolution L r₀ v a b I s ω Y σ t) ∧
    sliceNorm L d k 1 (prefixSolution L r₀ v a b I s ω Y σ t) ≤
      ENNReal.ofReal ((normCost k).toReal * impulseConstant hc' k * A * W *
        (B ^ (2*γ - 2) + c⁻¹) * (√B * d^3 * sigma d) *
        Real.exp (-(c / bandTime d (√B)⁻¹ * (t-σ)))) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hν : 0 < (√B)⁻¹ := by positivity
  have hT := bandTime_pos hd' hν
  obtain ⟨hs', hb⟩ := hv.prefix_heat_one hL hd' hr hk hσ ht hs (Scale.τ_pos hB)
    hsp hc hc' hν hA hW hw (D := 0) (fun _ _ hj _ => sub_nonneg.mpr (hj.trans ht)) hY
  rw [max_eq_left (sub_nonneg.mpr ht)] at hb
  refine ⟨hs', hb.trans <| ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right ?_
    (Real.exp_pos _).le⟩
  have hm := (div_le_iff₀ hT).mp (spacing_heat_margin hB hd)
  have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
  have hcst := impulseConstant_pos hc' k
  have hsig := sigma_pos hd'
  refine (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (by positivity)).trans_eq ?_
  rw [bandTime_scale]
  ring

end CriticalNS.Damped

end Shard_DampedPrefixNorm

section Shard_BogovskiiCurlAdj

/-! Transpose of the curl preimage: with displacement z = u − y, one has (y − u) × f(y) = f(y) × z. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {ρ : Vec → ℝ} {f : Vec → Vec} {A B : ℝ}

@[expose] def curlAdj (ρ : Vec → ℝ) (f : Vec → Vec) (x : Vec) : Vec :=
  WithLp.toLp 2 fun i =>
    weighted id ρ (fun y => f y (i+1)) id x (i+2) -
    weighted id ρ (fun y => f y (i+2)) id x (i+1)

theorem curlAdj_apply (ρ : Vec → ℝ) (f : Vec → Vec) (x : Vec) (i : Axis) :
    curlAdj ρ f x i =
      weighted id ρ (fun y => f y (i+1)) id x (i+2) -
      weighted id ρ (fun y => f y (i+2)) id x (i+1) := rfl

theorem tsupport_coord (g : Vec → Vec) (i : Axis) :
    tsupport (fun x => g x i) ⊆ tsupport g :=
  tsupport_comp_subset (g := fun z : Vec => z i) rfl _

theorem tsupport_curlAdj (hρ : HasCompactSupport ρ) (hf : HasCompactSupport f) :
    tsupport (curlAdj ρ f) ⊆ segJoin (tsupport ρ) (tsupport f) := by
  refine closure_minimal ?_ (isCompact_segJoin hρ hf).isClosed
  intro x hx
  by_contra h
  have hz (j : Axis) : weighted id ρ (fun y => f y j) id x = 0 := by
    by_contra hn
    obtain ⟨p,⟨⟨h₁,h₂⟩,ht⟩,he⟩ := support_weighted id ρ (fun y => f y j) id hn
    exact h ⟨p,⟨⟨h₁,tsupport_coord f j h₂⟩,ht⟩,he⟩
  apply hx
  ext i
  simp only [curlAdj_apply,hz,PiLp.zero_apply,sub_zero]

theorem contDiff_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) :
    ContDiff ℝ ∞ (curlAdj ρ f) := by
  have hc (j : Axis) := contDiff_weighted hρ ((contDiff_piLp 2).mp hf j) hsρ
    ((tsupport_coord _ j).trans hsf) contDiff_id contDiff_id
  exact (contDiff_piLp 2).mpr fun i =>
    ((contDiff_piLp 2).mp (hc (i+1)) (i+2)).sub ((contDiff_piLp 2).mp (hc (i+2)) (i+1))

theorem dirs_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g h : Vec → F} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (l : List Vec) :
    dirs l (g-h) = dirs l g - dirs l h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [dirs_cons,ih,dirs_cons,dirs_cons]
    funext x
    unfold dir
    rw [fderiv_sub ((contDiff_dirs hg l).differentiable (by simp) x)
      ((contDiff_dirs hh l).differentiable (by simp) x)]
    rfl

theorem dirs_coord (hf : ContDiff ℝ ∞ f) (l : List Vec) (i : Axis) :
    dirs l (fun x => f x i) = fun x => dirs l f x i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [dirs_cons,ih,dirs_cons]
    funext x
    let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := ((contDiff_dirs hf l).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun T : Vec →L[ℝ] ℝ => T a) ((L.hasFDerivAt.comp x h).fderiv)

theorem dirs_curlAdj_apply (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (x : Vec) (i : Axis) :
    dirs l (curlAdj ρ f) x i =
      dirs l (weighted id ρ (fun y => f y (i+1)) id) x (i+2) -
      dirs l (weighted id ρ (fun y => f y (i+2)) id) x (i+1) := by
  have hc (j : Axis) := contDiff_weighted hρ ((contDiff_piLp 2).mp hf j) hsρ
    ((tsupport_coord _ j).trans hsf) contDiff_id contDiff_id
  rw [← congrFun (dirs_coord (contDiff_curlAdj hρ hf hsρ hsf) l i) x]
  change dirs l ((fun y => weighted id ρ (fun z => f z (i+1)) id y (i+2)) -
    (fun y => weighted id ρ (fun z => f z (i+2)) id y (i+1))) x = _
  rw [dirs_sub ((contDiff_piLp 2).mp (hc (i+1)) (i+2)) ((contDiff_piLp 2).mp (hc (i+2)) (i+1)),
    dirs_coord (hc (i+1)),dirs_coord (hc (i+2))]
  rfl

theorem norm_dirs_curlAdj_apply (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (x : Vec) (i : Axis) :
    ‖dirs l (curlAdj ρ f) x i‖ ≤
      ‖dirs l (weighted id ρ (fun y => f y (i+1)) id) x‖ +
      ‖dirs l (weighted id ρ (fun y => f y (i+2)) id) x‖ := by
  rw [dirs_curlAdj_apply hρ hf hsρ hsf]
  exact (norm_sub_le _ _).trans (add_le_add (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _))

private theorem mass_dirs_curlAdj_apply (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (i : Axis) :
    mass (dirs l (fun x => curlAdj ρ f x i)) ≤
      mass (dirs l (weighted id ρ (fun y => f y (i+1)) id)) +
      mass (dirs l (weighted id ρ (fun y => f y (i+2)) id)) := by
  have hi (j : Axis) := integrable_dirs_weighted hρ ((contDiff_piLp 2).mp hf j) hsρ
    ((tsupport_coord _ j).trans hsf) contDiff_id contDiff_id l
  rw [dirs_coord (contDiff_curlAdj hρ hf hsρ hsf)]
  unfold mass
  rw [← integral_add (hi _).norm (hi _).norm]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((hi _).norm.add (hi _).norm)
    (Filter.Eventually.of_forall fun x => norm_dirs_curlAdj_apply hρ hf hsρ hsf l x i)

end CriticalNS.Bogovskii

end Shard_BogovskiiCurlAdj

section Shard_BogovskiiLeibniz

/-! Groups terms of ordered directional derivatives according to the number
of derivatives falling on the input; constants may vary independently with both
orders. -/

namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

/-! Here i counts the number of derivatives falling on the input. -/
@[expose] def leibnizSum (n : ℕ) (C : ℕ → ℕ → ℝ) :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C (n-i) i

theorem leibnizSum_zero (C : ℕ → ℕ → ℝ) : leibnizSum 0 C = C 0 0 := by
  simp [leibnizSum]

theorem leibnizSum_succ (n : ℕ) (C : ℕ → ℕ → ℝ) :
    leibnizSum (n+1) C = leibnizSum n (fun a b => C a (b+1)) +
      leibnizSum n (fun a b => C (a+1) b) := by
  unfold leibnizSum
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub,Nat.cast_add,
    add_mul,Finset.sum_add_distrib,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero]
  rw [add_assoc]
  congr 1
  rw [Finset.sum_range_succ,Finset.sum_range_succ' (n := n)]
  simp only [Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero,Nat.choose_zero_right,
    Nat.cast_one,one_mul,Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hit := Finset.mem_range.mp hi
  rw [show n - (i+1) + 1 = n-i by omega]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {A B : ℝ} {w : ℝ → ℝ}

theorem dirs_append (a b : List Vec) (g : Vec → F) :
    dirs (a++b) g = dirs a (dirs b g) := by
  induction a with
  | nil => rfl
  | cons v a ih => rw [List.cons_append, dirs_cons, dirs_cons, ih]

/-- Requires only termwise estimates at the orders actually used; M may be taken as the L¹ mass or a pointwise norm. -/
private theorem dirs_weighted_le_on (E : Set Vec) [CompleteSpace F] {K : Vec → F}
    (M : (Vec → F) → ℝ)
    (hplus : ∀ {g h : Vec → F}, Integrable g → Integrable h → M (g+h) ≤ M g + M h)
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w)
    (C : ℕ → ℕ → ℝ) {l : List Vec} (hl : ∀ v ∈ l, v ∈ E)
    (hterm : ∀ (a b : List Vec), a.length + b.length = l.length →
      (∀ v ∈ a, v ∈ E) → (∀ v ∈ b, v ∈ E) →
        M (weighted w (dirs a ρ) (dirs b f) K) ≤ C a.length b.length) :
    M (dirs l (weighted w ρ f K)) ≤ leibnizSum l.length C := by
  induction l using List.reverseRec generalizing ρ f C with
  | nil =>
    rw [List.length_nil,leibnizSum_zero]
    exact hterm [] [] rfl (by simp) (by simp)
  | append_singleton l v ih =>
    have hv := hl v (by simp)
    have hl' : ∀ z ∈ l, z ∈ E := fun z hz => hl z (by simp [hz])
    have hvs := (tsupport_dir v f).trans hsf
    have hvρ := (tsupport_dir v ρ).trans hsρ
    rw [dirs_append,dirs_cons,dirs_nil,dirs_dir_weighted hρ hf hsρ hsf hK hw,
      List.length_append,List.length_singleton,leibnizSum_succ]
    refine le_trans (hplus
      (integrable_dirs_weighted hρ (contDiff_dir v hf) hsρ hvs hK hw l)
      (integrable_dirs_weighted (contDiff_dir v hρ) hf hvρ hsf hK hw l)) (add_le_add ?_ ?_)
    · refine ih hρ (contDiff_dir v hf) hsρ hvs (fun a b => C a (b+1)) hl' ?_
      intro a b hab ha hb
      have h := hterm a (b++[v]) (by simp [← Nat.add_assoc,hab]) ha
        (by simp only [List.forall_mem_append,List.mem_singleton,forall_eq]; exact ⟨hb,hv⟩)
      rwa [dirs_append,dirs_cons,dirs_nil,List.length_append,List.length_singleton] at h
    · refine ih (contDiff_dir v hρ) hf hvρ hsf (fun a b => C (a+1) b) hl' ?_
      intro a b hab ha hb
      have h := hterm (a++[v]) b (by simp only [List.length_append,List.length_singleton]; omega)
        (by simp only [List.forall_mem_append,List.mem_singleton,forall_eq]; exact ⟨ha,hv⟩) hb
      rwa [dirs_append,dirs_cons,dirs_nil,List.length_append,List.length_singleton] at h

private theorem dirs_weighted_le [CompleteSpace F] {K : Vec → F}
    (M : (Vec → F) → ℝ)
    (hplus : ∀ {g h : Vec → F}, Integrable g → Integrable h → M (g+h) ≤ M g + M h)
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w)
    (C : ℕ → ℕ → ℝ) {l : List Vec} (hl : ∀ v ∈ l, ‖v‖ ≤ 1)
    (hterm : ∀ (a b : List Vec), a.length + b.length = l.length →
      (∀ v ∈ a, ‖v‖ ≤ 1) → (∀ v ∈ b, ‖v‖ ≤ 1) →
        M (weighted w (dirs a ρ) (dirs b f) K) ≤ C a.length b.length) :
    M (dirs l (weighted w ρ f K)) ≤ leibnizSum l.length C :=
  dirs_weighted_le_on {v | ‖v‖ ≤ 1} M hplus hρ hf hsρ hsf hK hw C hl hterm

end CriticalNS.Bogovskii

end Shard_BogovskiiLeibniz

section Shard_TensorRotation

/-!
Rotation acts on both spatial indices of a physical tensor. Directional signs
cancel in the contraction of row divergence, and symmetry, tracelessness,
ball support, and both total norms are compatible with rotation.
-/

namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart
open scoped Real ENNReal RealInnerProductSpace

variable {F H : TensorField} {u : Slice} {G : Residual} {D d r : ℝ}
  {m : (Axis → ℤ) → ℂ}

@[expose] def tensorAt (x : Torus) : TensorField →ₗ[ℝ] StressSpace where
  toFun F := tensorValue F x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tensorValue_sum {ι : Type*} (s : Finset ι) (f : ι → TensorField) (x : Torus) :
    tensorValue (∑ j ∈ s, f j) x = ∑ j ∈ s, tensorValue (f j) x := map_sum (tensorAt x) f s

private theorem tensorValue_smul (c : ℝ) (F : TensorField) (x : Torus) :
    tensorValue (c • F) x = c • tensorValue F x := rfl

theorem tensorValue_ext {F H : TensorField} (h : ∀ x, tensorValue F x = tensorValue H x) : F = H :=
  funext fun i => funext fun j => funext fun x =>
    congrArg (fun A : StressSpace => A j i) (h x)

@[expose] def pushTensor (g : Gamma) : TensorField →ₗ[ℝ] TensorField where
  toFun F := fun i j x => rotateStress g (tensorValue F (act g⁻¹ x)) j i
  map_add' F H := by
    apply tensorValue_ext
    intro x
    exact map_add (rotateStress g) (tensorValue F _) (tensorValue H _)
  map_smul' a F := by
    apply tensorValue_ext
    intro x
    exact map_smul (rotateStress g) a (tensorValue F _)

theorem pushTensor_apply (g : Gamma) (F : TensorField) (i j : Axis) (x : Torus) :
    pushTensor g F i j x = ((g.ε i : ℤ) : ℝ) *
      (((g.ε j : ℤ) : ℝ) * F (g.perm i) (g.perm j) (act g⁻¹ x)) := by
  change rotateStress g (tensorValue F (act g⁻¹ x)) j i = _
  rw [rotateStress_apply, PiLp.smul_apply, smul_eq_mul, rotate_apply, mul_left_comm]
  rfl

theorem tensorValue_push (g : Gamma) (F : TensorField) (x : Torus) :
    tensorValue (pushTensor g F) x = rotateStress g (tensorValue F (act g⁻¹ x)) := rfl

private theorem pushTensor_one (F : TensorField) : pushTensor 1 F = F := by
  apply tensorValue_ext
  intro x
  rw [tensorValue_push, inv_one, act_one, rotateStress_one]

private theorem pushTensor_mul (g h : Gamma) (F : TensorField) :
    pushTensor (g*h) F = pushTensor g (pushTensor h F) := by
  apply tensorValue_ext
  intro x
  rw [tensorValue_push, tensorValue_push, tensorValue_push, rotateStress_mul, mul_inv_rev, act_mul]

private theorem pushTensor_symmetric (g : Gamma) (h : ∀ x i j, F i j x = F j i x)
    (x : Torus) (i j : Axis) : pushTensor g F i j x = pushTensor g F j i x := by
  rw [pushTensor_apply, pushTensor_apply, h _ (g.perm i) (g.perm j), mul_left_comm]

private theorem pushTensor_trace (g : Gamma) (F : TensorField) (x : Torus) :
    (∑ i, pushTensor g F i i x) = ∑ i, F i i (act g⁻¹ x) := by
  rw [← Equiv.sum_comp g.perm (fun i => F i i (act g⁻¹ x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Int.units_eq_one_or (g.ε i) with h | h <;> simp [pushTensor_apply, h]

theorem smooth_pushTensor (hF : SmoothTensor F) (g : Gamma) : SmoothTensor (pushTensor g F) := by
  intro i j
  simp only [show pushTensor g F i j = _ from funext (pushTensor_apply g F i j)]
  exact ContDiff.mul contDiff_const (ContDiff.mul contDiff_const
    (smooth_act (hF (g.perm i) (g.perm j)) g⁻¹))

private theorem tensorDiv_pushTensor (hF : SmoothTensor F) (g : Gamma) :
    tensorDiv (pushTensor g F) = push g (tensorDiv F) := by
  ext x i
  rw [tensorDiv_apply, push, rotate_apply, tensorDiv_apply, Finset.mul_sum,
    ← Equiv.sum_comp g.perm (fun j => ((g.ε i : ℤ) : ℝ) * partialX j (F (g.perm i) j) (act g⁻¹ x))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := hF (g.perm i) (g.perm j)
  have ht : SmoothScalar (fun y => ((g.ε j : ℤ) : ℝ) * F (g.perm i) (g.perm j) (act g⁻¹ y)) :=
    ContDiff.mul contDiff_const (smooth_act hs g⁻¹)
  rw [funext (pushTensor_apply g F i j), partialX_const_mul ht, partialX_signed_act_inv hs]

private theorem symGradient_push (hu : SmoothSlice u) (g : Gamma) :
    symGradient (push g u) = pushTensor g (symGradient u) := by
  funext i j x
  simp only [symGradient, pushTensor_apply, Pi.add_apply, push, rotate_apply,
    partialX_const_mul (smooth_act (hu _) g⁻¹), partialX_act_inv (hu _)]
  ring

private theorem FiniteSymbol.tensor_push (hm : FiniteSymbol m) (g : Gamma)
    (he : ∀ k, m (act g k) = m k) (F : TensorField) :
    tensorMultiplier m (pushTensor g F) = pushTensor g (tensorMultiplier m F) := by
  funext i j x
  rw [tensorMultiplier, funext (pushTensor_apply g F i j), hm.scalar_const_mul, hm.scalar_const_mul,
    hm.scalar_act_inv g he, pushTensor_apply]
  rfl

private theorem greenSymbol_act (g : Gamma) (he : ∀ k, m (act g k) = m k) (k : Axis → ℤ) :
    greenSymbol m (act g k) = greenSymbol m k := by
  rw [greenSymbol, greenSymbol, he, frequencySquare_act]

private theorem bandStress_push (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) (g : Gamma) :
    bandStress hd hD (pushResidual g G) = pushTensor g (bandStress hd hD G) := by
  have hm := (finite_bandSymbol (div_pos hd hD)).green
  rw [bandStress, bandStress, hm.residual_push g (greenSymbol_act g (bandSymbol_act _ g)),
    symGradient_push (hm.smooth_residual_of_force (greenSymbol_zero _) h), map_smul]

@[expose] def EquivariantTensor (F : TensorField) : Prop := ∀ g, pushTensor g F = F

theorem EquivariantResidual.bandStress_eq (h : EquivariantResidual G)
    (hd : 0 < d) (hD : 0 < D) (hf : forceNorm G ≠ ∞) :
    EquivariantTensor (bandStress hd hD G) := by
  intro g
  rw [← bandStress_push hd hD hf, h g]

private theorem positionSymbol_act (D d₀ : ℝ) (j : ℕ) (g : Gamma) (k : Axis → ℤ) :
    positionSymbol D d₀ j (act g k) = positionSymbol D d₀ j k := by
  cases j with
  | zero => rw [positionSymbol_zero, lowSymbol_act]
  | succ j => rw [positionSymbol_succ, bandSymbol_act]

private theorem positionBand_push (hD : 0 < D) {d₀ : ℝ} (h₀ : 0 < d₀) (j : ℕ) (g : Gamma)
    (F : TensorField) :
    positionBand D d₀ j (pushTensor g F) = pushTensor g (positionBand D d₀ j F) :=
  (finite_positionSymbol hD h₀ j).tensor_push g (positionSymbol_act D d₀ j g) F

theorem EquivariantTensor.position (h : EquivariantTensor F) (hD : 0 < D) {d₀ : ℝ}
    (h₀ : 0 < d₀) (j : ℕ) : EquivariantTensor (positionBand D d₀ j F) := by
  intro g
  rw [← positionBand_push hD h₀, h g]

theorem EquivariantTensor.div (h : EquivariantTensor F) (hF : SmoothTensor F) :
    Equivariant (tensorDiv F) := by
  rw [equivariant_iff_push]
  intro g
  rw [← tensorDiv_pushTensor hF, h g]

private theorem physicalTensorPartial_push (hF : SmoothTensor F) (D : ℝ) (g : Gamma) (l : Axis) :
    physicalTensorPartial D [l] (pushTensor g F) =
      ((g.ε l : ℤ) : ℝ) • pushTensor g (physicalTensorPartial D [g.perm l] F) := by
  funext i j x
  let b := ((g.ε j : ℤ) : ℝ)
  have hs := hF (g.perm i) (g.perm j)
  have hb : SmoothScalar (fun y => b * F (g.perm i) (g.perm j) (act g⁻¹ y)) :=
    ContDiff.mul contDiff_const (smooth_act hs g⁻¹)
  simp only [physicalTensorPartial, partialsTensor, Pi.smul_apply, smul_eq_mul, partials_cons,
    partials_nil, pushTensor_apply, funext (pushTensor_apply g F i j)]
  rw [partialX_const_mul hb, partialX_const_mul (smooth_act hs g⁻¹), partialX_act_inv hs]
  simp only [b, List.length_singleton]
  ring

private theorem tensorGradient_push_apply (hF : SmoothTensor F) (D : ℝ) (g : Gamma)
    (x : Torus) (l : Axis) :
    tensorGradient D (pushTensor g F) x l = ((g.ε l : ℤ) : ℝ) •
      rotateStress g (tensorGradient D F (act g⁻¹ x) (g.perm l)) := by
  change tensorValue (physicalTensorPartial D [l] (pushTensor g F)) x = _
  rw [physicalTensorPartial_push hF, tensorValue_smul, tensorValue_push]
  rfl

private theorem norm_tensorGradient_push (hF : SmoothTensor F) (D : ℝ) (g : Gamma) (x : Torus) :
    ‖tensorGradient D (pushTensor g F) x‖ = ‖tensorGradient D F (act g⁻¹ x)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Equiv.sum_comp g.perm (fun j => ‖tensorGradient D F (act g⁻¹ x) j‖^2)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tensorGradient_push_apply hF]
  rcases Int.units_eq_one_or (g.ε l) with h | h <;> simp [h]

private theorem tensorMass_push (hD : 0 < D) (g : Gamma) (F : TensorField) :
    tensorMass (boxVolume D⁻¹) (pushTensor g F) = tensorMass (boxVolume D⁻¹) F := by
  rw [tensorMass_box hD, tensorMass_box hD]
  simp only [tensorMass, tensorValue_push, LinearIsometry.norm_map]
  rw [integral_act g⁻¹ (fun y => ‖tensorValue F y‖)]

private theorem tensorGradientMass_push (hD : 0 < D) (hF : SmoothTensor F) (g : Gamma) :
    tensorGradientMass D (pushTensor g F) = tensorGradientMass D F := by
  rw [tensorGradientMass_box hD, tensorGradientMass_box hD]
  simp only [norm_tensorGradient_push hF]
  rw [integral_act g⁻¹ (fun y => ‖tensorGradient D F y‖)]

theorem inner_rotate_inv (g : Gamma) (x y : Vec) :
    ⟪rotate g⁻¹ x, y⟫ = ⟪x, rotate g y⟫ := by
  rw [← rotate_inner g, rotate_inv, LinearIsometryEquiv.apply_symm_apply]

theorem inner_rotateStress_inv (g : Gamma) (A B : StressSpace) :
    ⟪rotateStress g⁻¹ A, B⟫ = ⟪A, rotateStress g B⟫ := by
  rw [← (rotateStress g).inner_map_map, ← rotateStress_mul, mul_inv_cancel, rotateStress_one]

theorem pushResidual_force_box (hD : 0 < D) (hu : SmoothSlice u) (g : Gamma) :
    pushResidual g (forceAction (boxVolume D⁻¹) u (smooth_integrable_finite hu)) =
      forceAction (boxVolume D⁻¹) (push g u) (smooth_integrable_finite (smooth_push hu g)) := by
  ext φ
  change (∫ x, ⟪push g⁻¹ φ.val x, u x⟫ ∂boxVolume D⁻¹) =
    ∫ x, ⟪φ.val x, push g u x⟫ ∂boxVolume D⁻¹
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD),
    ← integral_act g (fun x => ⟪φ.val x, push g u x⟫)]
  simp only [push, inv_inv, act_inv_act, inner_rotate_inv]

private theorem stressResidual_push (hD : 0 < D) (hF : SmoothTensor F) (g : Gamma) :
    stressResidual D (smooth_pushTensor hF g) = pushResidual g (stressResidual D hF) := by
  rw [stressResidual, stressResidual, pushResidual_force_box hD (hF.div.smul _)]
  ext φ
  change (∫ x, ⟪φ.val x, D⁻¹ • tensorDiv (pushTensor g F) x⟫ ∂boxVolume D⁻¹) =
    ∫ x, ⟪φ.val x, push g (D⁻¹ • tensorDiv F) x⟫ ∂boxVolume D⁻¹
  simp only [tensorDiv_pushTensor hF, push, Pi.smul_apply, map_smul]

theorem EquivariantTensor.residual (h : EquivariantTensor F) (hD : 0 < D)
    (hF : SmoothTensor F) : EquivariantResidual (stressResidual D hF) := by
  intro g
  rw [← stressResidual_push hD hF]
  ext φ
  rw [stressResidual_apply, stressResidual_apply, h g]

end CriticalNS.Fourier

end Shard_TensorRotation

section Shard_DampedResidual

/-!
# Physical Heat Impulses from Residual Dual Norms

Force and stress each admit polar-decomposition representatives agreeing on
mean-zero divergence-free test fields. Differentiating in heat age does not
increase the spatial derivative order required in subsequent transport estimates.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {L d ν s t c R A τ : ℝ} {Y : ℝ → Slice} {G : Residual}

@[expose] def residualInput (hd : 0 < d) (hL : 0 < L) (ν s : ℝ) (G : Residual) (t : ℝ) :=
  residualPotential hd hL ν G (t-s)

theorem heatImpulse_of_residual (hd : 0 < d) (hL : 0 < L) (ν s : ℝ)
    (hR : 0 ≤ R) (hf : forceNorm G ≤ ENNReal.ofReal R)
    (hm : stressNorm L G ≤ ENNReal.ofReal R) :
    HeatImpulse L d ν s R (residualInput hd hL ν s G) := by
  obtain ⟨μ, hμ, _, u, hu, hu', eu⟩ :=
    forceNorm_density (hf.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨η, hη, _, M, hM, hM', eM⟩ :=
    stressNorm_density (hm.trans_lt ENNReal.ofReal_lt_top).ne
  have h₁ := residualPotential_force hd hL ν hu eu
  have h₂ := residualPotential_stress hd hL ν hM eM
  refine ⟨μ, η, u, M, inferInstance, inferInstance, hu, hM, h₁.symm.trans h₂,
    hu'.trans_le (ENNReal.toReal_le_of_le_ofReal hR hf),
    hM'.trans_le (ENNReal.toReal_le_of_le_ofReal hR hm), ?_⟩
  funext t
  exact congrFun h₁ _

theorem HeatImpulse.smooth (h : HeatImpulse L d ν s R Y) (hd : 0 < d) (hL : 0 < L)
    (t : ℝ) : SmoothSlice (Y t) := by
  obtain ⟨μ, _, u, _, _, _, hu, _, _, _, _, rfl⟩ := h
  exact smooth_physicalPotential hd hL ν _ hu

theorem HeatImpulse.hasDerivAt (h : HeatImpulse L d ν s R Y) (hd : 0 < d) (hL : 0 < L)
    (t : ℝ) (x : Torus) : HasDerivAt (fun z => Y z x)
      ((ν / L^2) • laplacianSlice (Y t) x) t := by
  obtain ⟨μ, _, u, _, _, _, hu, _, _, _, _, rfl⟩ := h
  have h' := physicalPotential_heat_equation hd hL ν (t-s) hu x
  simpa only [one_smul, Function.comp_def] using
    h'.scomp t ((hasDerivAt_id' t).sub_const s)

private theorem physicalMixed_one_eq (hd : 0 < d) (hL : 0 < L) (ν t : ℝ)
    {μ : Measure Torus} {u : Slice} (hu : Integrable u μ) :
    physicalMixed L 1 [] (physicalPotential L d ν μ u) t =
      (ν / L^2) • laplacianSlice (physicalPotential L d ν μ u t) := by
  funext x
  rw [physicalMixed_iterated, iteratedDeriv_one]
  simp_rw [physicalMixed_zero]
  exact (physicalPotential_heat_equation hd hL ν t hu x).deriv


@[expose] def derivativeConstant (hc : c < 1/4) (k : ℕ) := (mixed_norm_estimates hc 1 k).choose

private theorem derivativeConstant_pos (hc : c < 1/4) (k : ℕ) : 0 < derivativeConstant hc k :=
  (mixed_norm_estimates hc 1 k).choose_spec.1

/-! Each heat derivative incurs T₀⁻¹, while spatial estimates still require only the same order k. -/
private theorem HeatImpulse.deriv_bounds (h : HeatImpulse L d ν s (A*τ) Y)
    (hc : c < 1/4) (k : ℕ) (hd : 0 < d) (hL : 0 < L) (hν : 0 ≤ ν) (ht : s ≤ t) :
    sliceNorm L d k 1 ((ν/L^2) • laplacianSlice (Y t)) ≤
      ENNReal.ofReal (derivativeConstant hc k * A * d * sigma d / bandTime d ν *
        (τ * Real.exp (-(c / bandTime d ν * (t-s))))) ∧
    sliceNorm L d k ∞ ((ν/L^2) • laplacianSlice (Y t)) ≤
      ENNReal.ofReal (derivativeConstant hc k * A / d^2 * sigma d / bandTime d ν *
        (τ * Real.exp (-(c / bandTime d ν * (t-s))))) := by
  obtain ⟨μ, η, u, M, _, _, hu, hM, he, hu', hM', rfl⟩ := h
  obtain ⟨h₁, h₂⟩ := (mixed_norm_estimates hc 1 k).choose_spec.2 1 le_rfl hd hL
    (mul_nonneg hν (sub_nonneg.mpr ht)) hu hM he
  have hm := impulseSize_le hd hu' hM'
  have hC := derivativeConstant_pos hc k
  have hh := heatFactor_nonneg hd.le (ν/d^2) (t-s) c 1 0
  rw [physicalMixed_one_eq hd hL ν (t-s) hu] at h₁ h₂
  constructor
  · refine h₁.trans <| ENNReal.ofReal_le_ofReal <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hh) hC.le).trans_eq ?_
    rw [heatFactor_bandTime _ _ _ _ hν, pow_one, pow_zero, div_one, div_mul_eq_mul_div c,
      mul_div_assoc c]
    ring
  · refine h₂.trans <| ENNReal.ofReal_le_ofReal <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
        (div_nonneg hh (pow_pos hd _).le)) hC.le).trans_eq ?_
    rw [heatFactor_bandTime _ _ _ _ hν, pow_one, pow_zero, div_one, div_mul_eq_mul_div c,
      mul_div_assoc c]
    have hD : (d^2)⁻¹ = d * (d^3)⁻¹ := by field_simp
    simp only [div_eq_mul_inv, hD]
    ring

end CriticalNS.Damped

end Shard_DampedResidual

section Shard_BogovskiiHigher

/-! Arbitrary-order endpoint estimates for the normalized derivative density, retaining the density constant and number of directions at each order. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff Real

variable {R : ℝ} {f : Vec → ℝ} {w : ℝ → ℝ} {d l : List Vec}

@[expose] def scaledDensity (hR : 0 < R) (d : List Vec) : Vec → ℝ :=
  R ^ d.length • dirs d (density hR)

theorem scaledDensity_nil (hR : 0 < R) : scaledDensity hR [] = density hR := by
  simp only [scaledDensity,List.length_nil,pow_zero,one_smul,dirs_nil]

theorem contDiff_scaledDensity (hR : 0 < R) (d : List Vec) : ContDiff ℝ ∞ (scaledDensity hR d) :=
  (contDiff_dirs (density_smooth hR) d).const_smul (R^d.length)

theorem tsupport_scaledDensity (hR : 0 < R) (d : List Vec) :
    tsupport (scaledDensity hR d) ⊆ closedBall 0 (R/16) :=
  (tsupport_comp_subset (g := fun t : ℝ => R ^ d.length • t) (smul_zero _) _).trans
    ((tsupport_dirs _ _).trans (density_tsupport hR).subset)

theorem dirs_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec → F}
    (hg : ContDiff ℝ ∞ g) (a : ℝ) (l : List Vec) : dirs l (a • g) = a • dirs l g := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [dirs_cons,ih,dirs_cons]
    funext x
    unfold dir
    rw [(((contDiff_dirs hg l).differentiable (by simp) x).hasFDerivAt.const_smul a).fderiv]
    rfl

theorem dirs_scaledDensity (hR : 0 < R) (d l : List Vec) :
    dirs l (scaledDensity hR d) = R ^ d.length • dirs (l++d) (density hR) := by
  rw [scaledDensity,dirs_smul (contDiff_dirs (density_smooth _) _),dirs_append]

theorem mass_dirs_scaledDensity (hR : 0 < R) (hd : ∀ v ∈ d, ‖v‖ ≤ 1)
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) :
    mass (dirs l (scaledDensity hR d)) ≤
      (R^l.length)⁻¹ * densityMass (l.length+d.length) := by
  have h := mass_density_dirs (l := l++d) hR (by rw [List.forall_mem_append]; exact ⟨hl,hd⟩)
  rw [dirs_scaledDensity,mass_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^d.length)]
  rw [List.length_append,pow_add] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R^d.length)).trans_eq (by field_simp)

theorem norm_dirs_scaledDensity (hR : 0 < R) (hd : ∀ v ∈ d, ‖v‖ ≤ 1)
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l (scaledDensity hR d) x‖ ≤
      ((R^3)⁻¹ * (R^l.length)⁻¹) * densityTop (l.length+d.length) := by
  have h := norm_density_dirs (l := l++d) hR (by rw [List.forall_mem_append]; exact ⟨hl,hd⟩) x
  rw [dirs_scaledDensity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^d.length)]
  rw [List.length_append,pow_add] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R^d.length)).trans_eq (by field_simp)

/-! Required directions may be restricted to E, for example the three coordinate axes. -/
theorem mass_higher_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
    (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hl : ∀ v ∈ l, v ∈ E)
    (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, v ∈ E) → mass (dirs b f) ≤ N b.length) :
    mass (dirs l (weighted w (scaledDensity hR d) f id)) ≤
      leibnizSum l.length (fun a b =>
        (∫ t in (0:ℝ)..1, ‖w t‖) * (17/16) * R *
        ((R^a)⁻¹ * densityMass (a+d.length) * N b)) := by
  refine dirs_weighted_le_on E mass mass_add_le (contDiff_scaledDensity hR d) hf
    (tsupport_scaledDensity hR d) hsf contDiff_id hw _ hl ?_
  intro a b hab ha hb
  have ha₁ : ∀ v ∈ a, ‖v‖ ≤ 1 := fun v h => hE v (ha v h)
  have hA := mass_dirs_scaledDensity hR hd ha₁
  have hB := hN b (by omega) hb
  have hC := integral_norm_weighted_id (contDiff_dirs (contDiff_scaledDensity hR d) a)
    (contDiff_dirs hf b) ((tsupport_dirs _ a).trans (tsupport_scaledDensity hR d))
    ((tsupport_dirs _ b).trans hsf) (by positivity) hw.continuous
  have hw₀ := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (f := fun t => ‖w t‖) (fun _ _ => norm_nonneg _)
  have hA₀ := (mass_nonneg _).trans hA
  refine hC.trans ?_
  change _ * (mass _ * mass _ * _) ≤ _
  calc
    _ ≤ (∫ t in (0:ℝ)..1, ‖w t‖) *
        (((R^a.length)⁻¹ * densityMass (a.length+d.length)) * N b.length * (R/16+R)) := by
      have hB₀ := mass_nonneg (dirs b f)
      gcongr
    _ = _ := by ring

private theorem mass_higher (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hl : ∀ v ∈ l, ‖v‖ ≤ 1)
    (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, ‖v‖ ≤ 1) → mass (dirs b f) ≤ N b.length) :
    mass (dirs l (weighted w (scaledDensity hR d) f id)) ≤
      leibnizSum l.length (fun a b =>
        (∫ t in (0:ℝ)..1, ‖w t‖) * (17/16) * R *
        ((R^a)⁻¹ * densityMass (a+d.length) * N b)) :=
  mass_higher_on (E := {v | ‖v‖ ≤ 1}) (fun _ h => h) hR hf hsf hw hd hl N hN

private theorem norm_higher (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hl : ∀ v ∈ l, ‖v‖ ≤ 1)
    (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, ‖v‖ ≤ 1) →
      ∀ x, ‖dirs b f x‖ ≤ N b.length) (x : Vec) :
    ‖dirs l (weighted w (scaledDensity hR d) f id) x‖ ≤
      leibnizSum l.length (fun a b =>
        (∫ t in (0:ℝ)..1, ‖w t‖) * (π*(17/16)^4) * R *
        ((R^a)⁻¹ * densityTop (a+d.length) * N b)) := by
  refine dirs_weighted_le (fun g => ‖g x‖) (fun _ _ => norm_add_le _ _)
    (contDiff_scaledDensity hR d) hf (tsupport_scaledDensity hR d) hsf contDiff_id hw _ hl ?_
  intro a b hab ha hb
  refine (norm_weighted_id ((tsupport_dirs _ a).trans (tsupport_scaledDensity hR d))
    ((tsupport_dirs _ b).trans hsf) (by positivity) (norm_dirs_scaledDensity hR hd ha)
    (hN b (by omega) hb) hw.continuous x).trans_eq ?_
  field_simp
  ring

end CriticalNS.Bogovskii

end Shard_BogovskiiHigher

section Shard_TensorAverage

/-!
Group-averages an arbitrary tensor, preserving symmetry and ball support without
increasing the mass or gradient total. Both the pointwise row divergence and the
projected row divergence in the sense of tests commute with averaging, without
requiring equivariance of the original tensor.
-/

namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart
open scoped Real ENNReal RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {V : ι → TensorField} {F : TensorField} {D r : ℝ}

@[expose] def tensorOrbit : TensorField →ₗ[ℝ] TensorField := ∑ g, pushTensor g

@[expose] def tensorAverage : TensorField →ₗ[ℝ] TensorField := (24 : ℝ)⁻¹ • tensorOrbit

private theorem tensorOrbit_apply (F : TensorField) : tensorOrbit F = ∑ g, pushTensor g F := by
  rw [tensorOrbit, LinearMap.sum_apply]

theorem tensorAverage_apply (F : TensorField) :
    tensorAverage F = (24 : ℝ)⁻¹ • ∑ g, pushTensor g F := by
  rw [tensorAverage, LinearMap.smul_apply, tensorOrbit_apply]

private theorem tensorOrbit_equivariant (F : TensorField) : EquivariantTensor (tensorOrbit F) := by
  intro g
  rw [tensorOrbit_apply, map_sum]
  simp_rw [← pushTensor_mul]
  exact Rotations.sum_mul_left g (fun h => pushTensor h F)

theorem tensorAverage_equivariant (F : TensorField) : EquivariantTensor (tensorAverage F) := by
  intro g
  rw [tensorAverage, LinearMap.smul_apply, map_smul, tensorOrbit_equivariant F g]

theorem EquivariantTensor.average_eq_self (h : EquivariantTensor F) :
    tensorAverage F = F := by
  simp [tensorAverage_apply, h _, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

private theorem tensorAverage_idempotent (F : TensorField) : tensorAverage (tensorAverage F) = tensorAverage F :=
  (tensorAverage_equivariant F).average_eq_self

theorem tensorAverage_symmetric (h : ∀ x i j, F i j x = F j i x)
    (x : Torus) (i j : Axis) : tensorAverage F i j x = tensorAverage F j i x := by
  simp only [tensorAverage_apply, Pi.smul_apply, Finset.sum_apply, pushTensor_symmetric _ h x i j]

private theorem tensorAverage_trace_zero (h : ∀ x, ∑ i, F i i x = 0) (x : Torus) :
    ∑ i, tensorAverage F i i x = 0 := by
  simp only [tensorAverage_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [pushTensor_trace, h, Finset.sum_const_zero, mul_zero]

theorem tensorAverage_zero_of_radius
    (h : ∀ x, r < D * flatDist x 0 → tensorValue F x = 0)
    {x : Torus} (hx : r < D * flatDist x 0) : tensorValue (tensorAverage F) x = 0 := by
  have he (g : Gamma) : tensorValue F (act g⁻¹ x) = 0 :=
    h _ (by simpa only [act_zero] using (show r < D * flatDist (act g⁻¹ x) (act g⁻¹ 0) from
      by rw [flatDist_act]; exact hx))
  simp only [tensorAverage_apply, tensorValue_smul, tensorValue_sum, tensorValue_push,
    he, map_zero, Finset.sum_const_zero, smul_zero]

theorem tensorSum_entry (V : ι → TensorField) (i j : Axis) :
    (∑ a, V a) i j = fun x => ∑ a, V a i j x := by
  funext x
  simp only [Finset.sum_apply]

theorem smoothTensor_sum (hV : ∀ a, SmoothTensor (V a)) : SmoothTensor (∑ a, V a) := by
  intro i j
  rw [tensorSum_entry]
  exact ContDiff.sum (fun a _ => hV a i j)

theorem smooth_tensorAverage (hF : SmoothTensor F) : SmoothTensor (tensorAverage F) := by
  rw [tensorAverage_apply]
  exact smoothTensor_smul (smoothTensor_sum (fun g => smooth_pushTensor hF g)) _

theorem tensorDiv_sum (hV : ∀ a, SmoothTensor (V a)) :
    tensorDiv (∑ a, V a) = ∑ a, tensorDiv (V a) := by
  ext x i
  rw [tensorDiv_apply]
  conv_rhs => rw [Finset.sum_apply]
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change _ = P (∑ a, tensorDiv (V a) x)
  rw [map_sum]
  change _ = ∑ a, tensorDiv (V a) x i
  simp_rw [tensorDiv_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tensorSum_entry, partialX_sum _ (g := fun a => V a i j) (fun a _ => hV a i j)]

theorem tensorDiv_average (hF : SmoothTensor F) :
    tensorDiv (tensorAverage F) = Rotations.average (tensorDiv F) := by
  have hv (g : Gamma) := smooth_pushTensor hF g
  rw [tensorAverage_apply, tensorDiv_smul (smoothTensor_sum hv), tensorDiv_sum hv,
    Rotations.average, orbit_eq_sum]
  simp only [tensorDiv_pushTensor hF]

private theorem leray_tensorDiv_average (hF : SmoothTensor F) :
    leray (tensorDiv (tensorAverage F)) = Rotations.average (leray (tensorDiv F)) := by
  rw [tensorDiv_average hF, leray_average hF.div]

private theorem physicalTensorPartial_smul (hF : SmoothTensor F) (D a : ℝ) (js : List Axis) :
    physicalTensorPartial D js (a • F) = a • physicalTensorPartial D js F := by
  rw [physicalTensorPartial, partialsTensor_smul hF, physicalTensorPartial, smul_comm]

private theorem physicalTensorPartial_sum (hV : ∀ a, SmoothTensor (V a)) (D : ℝ) (l : Axis) :
    physicalTensorPartial D [l] (∑ a, V a) = ∑ a, physicalTensorPartial D [l] (V a) := by
  funext i j x
  rw [tensorSum_entry]
  change (D^1)⁻¹ * partialX l ((∑ a, V a) i j) x =
    ∑ a, (D^1)⁻¹ * partialX l (V a i j) x
  rw [tensorSum_entry, partialX_sum _ (g := fun a => V a i j) (fun a _ => hV a i j), Finset.mul_sum]

private theorem tensorGradient_smul (hF : SmoothTensor F) (D a : ℝ) (x : Torus) :
    tensorGradient D (a • F) x = a • tensorGradient D F x := by
  apply PiLp.ext
  intro l
  change tensorValue (physicalTensorPartial D [l] (a • F)) x = _
  rw [physicalTensorPartial_smul hF]
  rfl

theorem tensorGradient_sum (hV : ∀ a, SmoothTensor (V a)) (D : ℝ) (x : Torus) :
    tensorGradient D (∑ a, V a) x = ∑ a, tensorGradient D (V a) x := by
  apply PiLp.ext
  intro l
  change tensorValue (physicalTensorPartial D [l] (∑ a, V a)) x = _
  rw [physicalTensorPartial_sum hV, tensorValue_sum]
  exact (map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => StressSpace) l)
    (fun a => tensorGradient D (V a) x) Finset.univ).symm

private theorem norm_tensorAverage_le (F : TensorField) (x : Torus) :
    ‖tensorValue (tensorAverage F) x‖ ≤ (24 : ℝ)⁻¹ * ∑ g : Gamma, ‖tensorValue F (act g⁻¹ x)‖ := by
  rw [tensorAverage_apply, tensorValue_smul, tensorValue_sum, norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (24:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
  simp only [tensorValue_push, LinearIsometry.norm_map]

private theorem norm_tensorGradient_average_le (hF : SmoothTensor F) (D : ℝ) (x : Torus) :
    ‖tensorGradient D (tensorAverage F) x‖ ≤
      (24 : ℝ)⁻¹ * ∑ g : Gamma, ‖tensorGradient D F (act g⁻¹ x)‖ := by
  have hv (g : Gamma) := smooth_pushTensor hF g
  rw [tensorAverage_apply, tensorGradient_smul (smoothTensor_sum hv), tensorGradient_sum hv, norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (24:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
  simp only [norm_tensorGradient_push hF]

private theorem integral_le_orbit_average {f h : Torus → ℝ} (hf : ∀ x, 0 ≤ f x) (hh : Integrable h dx)
    (hb : ∀ x, f x ≤ (24:ℝ)⁻¹ * ∑ g : Gamma, h (act g⁻¹ x)) :
    (∫ x, f x ∂dx) ≤ ∫ x, h x ∂dx := by
  have hi (g : Gamma) : Integrable (fun x => h (act g⁻¹ x)) dx :=
    (measurePreserving_act g⁻¹).integrable_comp_of_integrable hh
  refine (integral_mono_of_nonneg (ae_of_all _ hf)
    ((integrable_finsetSum _ (fun g _ => hi g)).const_mul _) (ae_of_all _ hb)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ (fun g _ => hi g)]
  simp only [integral_act, Finset.sum_const, Finset.card_univ, card_gamma,
    nsmul_eq_mul, Nat.cast_ofNat, inv_mul_cancel_left₀ (by norm_num : (24:ℝ) ≠ 0)]

private theorem tensorMass_average_le (hD : 0 < D) (hi : Integrable (tensorValue F) dx) :
    tensorMass (boxVolume D⁻¹) (tensorAverage F) ≤ tensorMass (boxVolume D⁻¹) F := by
  rw [tensorMass_box hD, tensorMass_box hD]
  exact mul_le_mul_of_nonneg_left (integral_le_orbit_average (fun _ => norm_nonneg _)
    hi.norm (norm_tensorAverage_le F)) (by positivity)

private theorem tensorGradientMass_average_le (hD : 0 < D) (hF : SmoothTensor F) :
    tensorGradientMass D (tensorAverage F) ≤ tensorGradientMass D F := by
  rw [tensorGradientMass_box hD, tensorGradientMass_box hD]
  exact mul_le_mul_of_nonneg_left (integral_le_orbit_average (fun _ => norm_nonneg _)
    ((continuous_tensorGradient hF D).norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (norm_tensorGradient_average_le hF D)) (by positivity)

private theorem stressResidual_smul (D : ℝ) (hF : SmoothTensor F) (a : ℝ) :
    stressResidual D (smoothTensor_smul hF a) = a • stressResidual D hF := by
  ext φ
  rw [LinearMap.smul_apply, stressResidual_apply, stressResidual_apply, tensorDiv_smul hF]
  simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul, smul_eq_mul, mul_left_comm]

theorem stressResidual_average (hD : 0 < D) (hF : SmoothTensor F) :
    stressResidual D (smooth_tensorAverage hF) = residualAverage (stressResidual D hF) := by
  have hv (g : Gamma) := smooth_pushTensor hF g
  have he : stressResidual D (smooth_tensorAverage hF) =
      stressResidual D (smoothTensor_smul (smoothTensor_sum hv) (24:ℝ)⁻¹) := by
    ext φ
    rw [stressResidual_apply, stressResidual_apply, tensorAverage_apply]
  rw [he, stressResidual_smul D (smoothTensor_sum hv), ← stressResidual_sum_of_eq hD hv (smoothTensor_sum hv) rfl,
    residualAverage_apply]
  simp only [stressResidual_push hD hF]

private theorem stressResidual_average_eq {G : Residual} (hD : 0 < D) (hF : SmoothTensor F)
    (he : stressResidual D hF = G) (hG : EquivariantResidual G) :
    stressResidual D (smooth_tensorAverage hF) = G := by
  rw [stressResidual_average hD hF, he, hG.average_eq_self]

theorem tensorAverage_mass_gradient_le (hD : 0 < D) (hF : SmoothTensor F) :
    tensorMass (boxVolume D⁻¹) (tensorAverage F) + tensorGradientMass D (tensorAverage F) ≤
      tensorMass (boxVolume D⁻¹) F + tensorGradientMass D F :=
  add_le_add (tensorMass_average_le hD ((continuous_tensorValue hF).integrable_of_hasCompactSupport
    (.of_compactSpace _))) (tensorGradientMass_average_le hD hF)

end CriticalNS.Fourier

end Shard_TensorAverage

section Shard_BogovskiiHigherLog

/-! Leaves one input derivative to integration by parts in displacement, counting all remaining directional derivatives at their exact orders. -/

namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff

variable {f ρ : Vec → ℝ} {R s P : ℝ} {u v : Vec} {w : ℝ → ℝ} {d l : List Vec}

theorem dir_comm (hf : ContDiff ℝ ∞ f) (v u : Vec) :
    dir v (dir u f) = dir u (dir v f) := by
  funext x
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (show ContDiff ℝ ∞ (fderiv ℝ f) from hf.fderiv_right (by simp)).differentiable (by simp) x
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hu : DifferentiableAt ℝ (fun _ : Vec => u) x := differentiableAt_const _
  have hv : DifferentiableAt ℝ (fun _ : Vec => v) x := differentiableAt_const _
  unfold dir
  rw [fderiv_clm_apply hD hu,fderiv_clm_apply hD hv]
  simp only [add_apply,comp_apply,flip_apply,fderiv_const_apply,zero_apply,map_zero,
    zero_add,hsym.eq v u]

private theorem dirs_dir_comm (hf : ContDiff ℝ ∞ f) (v : Vec) (l : List Vec) :
    dirs l (dir v f) = dir v (dirs l f) := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [dirs_cons,dirs_cons,ih,dir_comm (contDiff_dirs hf l) u v]

private theorem mass_profile_input_log (hR : 0 < R) (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (R/16)) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hP : mass ρ ≤ P) (hP' : mass (dir v ρ) ≤ R⁻¹ * P)
    (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (weighted w ρ (dir v f) id) ≤
      (1+17/16)*P * (Real.log (R/s) * mass f + s * mass (dir v f)) := by
  have hpos := (mass_nonneg _).trans hP
  have h₁ := mass_nonneg f
  have h₂ := mass_nonneg (dir v f)
  have h₃ := mass_nonneg ρ
  have h₄ := mass_nonneg (dir v ρ)
  have hδ := (div_le_one hR).2 hsR
  have hL := Real.log_nonneg ((one_le_div hs).2 hsR)
  have h := mass_weighted_dir_input hρ hf hsρ hsf (by positivity) hw hw₁ (div_pos hs hR) hδ v
  rw [one_div,inv_div] at h
  refine h.trans ?_
  have hc : Real.log (R/s) - 1 + s/R ≤ Real.log (R/s) := by linarith
  calc
    _ ≤ Real.log (R/s) * (P * 1 * mass f) +
        Real.log (R/s) * ((R/16+R) * (R⁻¹ * P) * mass f) +
        s/R * (P * mass (dir v f) * (R/16+R)) := by gcongr
    _ = (1+17/16)*P * (Real.log (R/s) * mass f) + (17/16)*P * (s * mass (dir v f)) := by
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_add ((1+17/16)*P)]
      gcongr
      norm_num

@[expose] def derivativeCost (n : ℕ) : ℝ := densityMass n + densityMass (n+1)

theorem derivativeCost_nonneg (n : ℕ) : 0 ≤ derivativeCost n :=
  add_nonneg (densityMass_nonneg _) (densityMass_nonneg _)

private theorem mass_dirs_profile (hR : 0 < R) (hd : ∀ v ∈ d, ‖v‖ ≤ 1)
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) :
    mass (dirs l (scaledDensity hR d)) ≤ (R^l.length)⁻¹ * derivativeCost (l.length+d.length) :=
  (mass_dirs_scaledDensity hR hd hl).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (densityMass_nonneg _)) (by positivity))

private theorem mass_dir_dirs_profile (hR : 0 < R) (hd : ∀ v ∈ d, ‖v‖ ≤ 1)
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    mass (dir v (dirs l (scaledDensity hR d))) ≤
      R⁻¹ * ((R^l.length)⁻¹ * derivativeCost (l.length+d.length)) := by
  have h := mass_dirs_scaledDensity (l := v::l) hR hd (by simp [hv]; exact hl)
  rw [dirs_cons,List.length_cons,pow_succ,mul_inv,mul_comm _ R⁻¹,
    show l.length+1+d.length=l.length+d.length+1 by omega,mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (densityMass_nonneg _)) (by positivity))
      (by positivity))

/-! Required directions may be restricted to E, for example the three coordinate axes. -/
theorem mass_higher_input_log_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
    (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hl : ∀ v ∈ l, v ∈ E)
    (hv : v ∈ E) (hs : 0 < s) (hsR : s ≤ R)
    (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length+1 → (∀ v ∈ b, v ∈ E) → mass (dirs b f) ≤ N b.length) :
    mass (dirs l (weighted w (scaledDensity hR d) (dir v f) id)) ≤
      leibnizSum l.length (fun a b =>
        (1+17/16) * ((R^a)⁻¹ * derivativeCost (a+d.length)) *
          (Real.log (R/s) * N b + s * N (b+1))) := by
  refine dirs_weighted_le_on E mass mass_add_le (contDiff_scaledDensity hR d) (contDiff_dir v hf)
    (tsupport_scaledDensity hR d) ((tsupport_dir v f).trans hsf) contDiff_id hw _ hl ?_
  intro a b hab ha hb
  have ha₁ : ∀ v ∈ a, ‖v‖ ≤ 1 := fun v h => hE v (ha v h)
  rw [dirs_dir_comm hf]
  refine (mass_profile_input_log hR (contDiff_dirs (contDiff_scaledDensity hR d) a)
    (contDiff_dirs hf b) ((tsupport_dirs _ a).trans (tsupport_scaledDensity hR d))
    ((tsupport_dirs _ b).trans hsf) hw.continuous hw₁ (mass_dirs_profile hR hd ha₁)
    (mass_dir_dirs_profile hR hd ha₁ (hE v hv)) (hE v hv) hs hsR).trans ?_
  have h₀ := derivativeCost_nonneg (a.length+d.length)
  have h₁ := hN b (by omega) hb
  have h₂ := hN (v::b) (by rw [List.length_cons]; omega) (by simp [hv]; exact hb)
  rw [dirs_cons,List.length_cons] at h₂
  have hL := Real.log_nonneg ((one_le_div hs).2 hsR)
  gcongr

private theorem mass_higher_input_log (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hl : ∀ v ∈ l, ‖v‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R)
    (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length+1 → (∀ v ∈ b, ‖v‖ ≤ 1) → mass (dirs b f) ≤ N b.length) :
    mass (dirs l (weighted w (scaledDensity hR d) (dir v f) id)) ≤
      leibnizSum l.length (fun a b =>
        (1+17/16) * ((R^a)⁻¹ * derivativeCost (a+d.length)) *
          (Real.log (R/s) * N b + s * N (b+1))) :=
  mass_higher_input_log_on (E := {v | ‖v‖ ≤ 1}) (fun _ h => h) hR hf hsf hw hw₁ hd hl hv hs hsR N hN

private theorem mass_dir_scaledDensity_log (hR : 0 < R) (hf : ContDiff ℝ ∞ f)
    (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (dir v (weighted w (scaledDensity hR d) f id)) ≤
      (1+17/16) * derivativeCost d.length *
        ((1 + Real.log (R/s)) * mass f + s * mass (dir v f)) := by
  have h := mass_profile_log hR (contDiff_dirs (contDiff_scaledDensity hR d) []) hf
    (tsupport_scaledDensity hR d) hsf hw hw₁ (mass_dirs_profile hR hd (l := []) (by simp))
    (mass_dir_dirs_profile hR hd (l := []) (by simp) hv) hv hs hsR
  simpa only [dirs_nil,List.length_nil,Nat.zero_add,pow_zero,inv_one,one_mul] using h

end CriticalNS.Bogovskii

end Shard_BogovskiiHigherLog

section Shard_HeatCenter

/-! After centering the original distribution, the finite options remain exactly centered on the band-limited potential at any heat age. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {G : ι → Residual}
  {D r d : ℝ}

private theorem weighted_symbol {m : Freq → ℂ} (hm : FiniteSymbol m) (p : ι → ℝ) (G : ι → Residual) :
    hm.residual (∑ i, p i • G i) = ∑ i, p i • hm.residual (G i) := by
  funext x
  ext j
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj j
  rw [Finset.sum_apply]
  change _ = L (∑ i, _)
  rw [map_sum]
  simp only [hm.residual_apply,LinearMap.sum_apply,LinearMap.smul_apply,Pi.smul_apply,map_smul]
  rfl

theorem weighted_band (hd : 0 < d) (hD : 0 < D) (p : ι → ℝ) (G : ι → Residual) :
    residualBand hd hD (∑ i, p i • G i) = ∑ i, p i • residualBand hd hD (G i) := by
  simp only [residualBand,FiniteSymbol.physicalResidual,weighted_symbol,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem weighted_potential (hd : 0 < d) (hD : 0 < D) (ν t : ℝ)
    (p : ι → ℝ) (hf : ∀ i, forceNorm (G i) ≠ ⊤) :
    residualPotential hd hD ν (∑ i, p i • G i) t =
      ∑ i, p i • residualPotential hd hD ν (G i) t := by
  have hm := finite_heatBandSymbol hd hD ν t
  have hs (i) := hm.smooth_residual_of_force (heatBandSymbol_zero _ _ _ _) (hf i)
  simp only [residualPotential,weighted_symbol]
  rw [vectorPotential_sum (V := fun i => p i • hm.residual (G i)) (fun i => (hs i).smul _),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vectorPotential_smul (hs i),smul_comm]

theorem weighted_band_center (hd : 0 < d) (hD : 0 < D) (hr : 0 < r) (hrd : r ≤ d)
    (hc : ∀ φ ∈ bandTests (freqBall (r/D) 2), (∑ i, p i • G i) φ = 0) :
    (∑ i, p i • residualBand hd hD (G i)) = 0 := by
  rw [← weighted_band, band_centered hd hD hr hrd hc]

theorem weighted_heat_center (hd : 0 < d) (hD : 0 < D) (hr : 0 < r) (hrd : r ≤ d)
    (hc : ∀ φ ∈ bandTests (freqBall (r/D) 2), (∑ i, p i • G i) φ = 0)
    (hf : ∀ i, forceNorm (G i) ≠ ⊤) (ν s t : ℝ) :
    (∑ i, p i • residualInput hd hD ν s (G i) t) = 0 := by
  have hm := finite_heatBandSymbol hd hD ν (t-s)
  have hz (k) (hk : k ∉ freqBall (r/D) 2) : heatBandSymbol D d ν (t-s) (-k) = 0 := by
    rw [heatBandSymbol_eq hd, band_outside hD hr hrd k hk, smul_zero]
  simp only [residualInput]
  rw [← weighted_potential hd hD ν (t-s) p hf, residualPotential,
    symbol_centered hm hz hc, vectorPotential_zero, smul_zero]

end CriticalNS.Scheme

end Shard_HeatCenter

section Shard_MeanResidual

/-! Test-by-test expectation and centering of projected sources over the probability space, avoiding any choice of topology on the full distribution space. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {q : X → Residual} {A : ℝ}

@[expose] def meanResidual (μ : Measure X) [IsFiniteMeasure μ] (q : X → Residual)
    (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ) : Residual where
  toFun φ := ∫ x, q x φ ∂μ
  map_add' := by
    intro φ ψ
    simp only [map_add]
    exact integral_add ((hc φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hc ψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' := by
    intro r φ
    simp only [map_smul,RingHom.id_apply,integral_smul]

theorem mean_apply (μ : Measure X) [IsFiniteMeasure μ] (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (φ : SpatialTest) :
    meanResidual μ q hc φ = ∫ x, q x φ ∂μ := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E} {μ : Measure X} [IsProbabilityMeasure μ]

private theorem mean_dualSize (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (hA : 0 ≤ A) (hb : ∀ᵐ x ∂μ, dualSize J (q x) ≤ ENNReal.ofReal A) :
    dualSize J (meanResidual μ q hc) ≤ ENNReal.ofReal A := by
  refine (dualSize_le_iff hA).mpr fun φ hφ => ?_
  rw [mean_apply]
  refine (abs_integral_le_integral_abs).trans ?_
  have hi := (hc φ).abs.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_ae hi (integrable_const A) ?_).trans_eq (by simp)
  filter_upwards [hb] with x hx
  exact (dualSize_le_iff hA).mp hx φ hφ

theorem center_dualSize (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (hA : 0 ≤ A) (hb : ∀ᵐ x ∂μ, dualSize J (q x) ≤ ENNReal.ofReal A)
    {x : X} (hx : dualSize J (q x) ≤ ENNReal.ofReal A) :
    dualSize J (q x - meanResidual μ q hc) ≤ ENNReal.ofReal (2*A) := by
  refine (dualSize_le_iff (by positivity)).mpr fun φ hφ => ?_
  rw [LinearMap.sub_apply,two_mul]
  exact (abs_sub _ _).trans (add_le_add ((dualSize_le_iff hA).mp hx _ hφ)
    ((dualSize_le_iff hA).mp (mean_dualSize hc hA hb) _ hφ))

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem continuous_average (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (φ : SpatialTest) : Continuous fun x => residualAverage (q x) φ := by
  simp only [residualAverage_apply, LinearMap.smul_apply, LinearMap.sum_apply, pushResidual_apply, smul_eq_mul]
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ => hc _)

private theorem mean_average (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    :
    meanResidual μ (fun x => residualAverage (q x)) (continuous_average hc) = residualAverage (meanResidual μ q hc) := by
  ext φ
  simp only [mean_apply, residualAverage_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    pushResidual_apply, smul_eq_mul]
  rw [integral_const_mul,integral_finsetSum]
  · exact fun g _ => (hc _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


end CriticalNS.Scheme

end Shard_MeanResidual

section Shard_SphereImpulse

/-! Compensating pulse of Section 5: starting from the ball center, averages
the amplitude derivative over the entire time window. Given the primary option,
both amplitude and travel are independent of direction. -/

namespace CriticalNS.Directions

open MeasureTheory Set Filter Metric CriticalNS.Fourier Chart Rotations
open scoped Real RealInnerProductSpace Topology ContDiff ENNReal


open Pulse CriticalNS.Scheme
variable {A : ℝ → ℝ} {a b : ℝ}

private theorem continuous_distance (hA : Continuous A) (a : ℝ) :
    Continuous fun t => ∫ r in a..t, A r := by
  exact continuous_iff_continuousAt.mpr fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable a t)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt).continuousAt

private theorem flux_integral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {g r : Y → ℝ} (hg : Integrable g ν) (hr : Measurable r) (φ : SpatialTest) :
    (∫ x, (∫ t, g t * ⟪x.val,φ.val (wrap (r t • x.val))⟫ ∂ν) ∂sphereLaw) = 0 := by
  let f := fun (x : UnitVector) (t : Y) => ⟪x.val,φ.val (wrap (r t • x.val))⟫
  have hφ := (test_smooth φ).continuous
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hdom : Integrable (fun p : UnitVector × Y => C * ‖g p.2‖) (sphereLaw.prod ν) :=
    (integrable_const C).mul_prod hg.norm
  have hmg : AEStronglyMeasurable (fun p : UnitVector × Y => g p.2) (sphereLaw.prod ν) := by
    simpa using ((integrable_const (1 : ℝ)).mul_prod hg).aestronglyMeasurable
  have hmf : Measurable (Function.uncurry f) := by
    have hx := (measurable_subtype_coe.comp
      (measurable_fst : Measurable (Prod.fst : UnitVector × Y → UnitVector)))
    have hy := hφ.measurable.comp (wrap_continuous.measurable.comp
      ((hr.comp measurable_snd).smul hx))
    exact (continuous_fst.inner continuous_snd : Continuous (fun p : Vec × Vec => ⟪p.1,p.2⟫)).measurable.comp
      (hx.prodMk hy)
  have hi : Integrable (Function.uncurry fun x t => g t * f x t) (sphereLaw.prod ν) := by
    refine hdom.mono' (hmg.mul hmf.aestronglyMeasurable) (ae_of_all _ ?_)
    rintro ⟨x,t⟩
    change ‖g t * f x t‖ ≤ C * ‖g t‖
    rw [norm_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm x.val _).trans ?_) (norm_nonneg _)
    rw [vector_norm,one_mul]
    exact hC _ trivial
  rw [integral_integral_swap hi]
  simp only [f, integral_const_mul, flux_zero, mul_zero,integral_zero]

@[expose] def radialImpulse (hab : a ≤ b) (hA : Continuous A)
    (hac : AbsolutelyContinuousOnInterval A a b) (D R : ℝ) (x : UnitVector) : Residual :=
  windowImpulse hab (idealPath_motion hA.continuousOn 0 x.val) hac D R 0

theorem radialImpulse_zero (hab : a ≤ b) (hA : Continuous A)
    (hac : AbsolutelyContinuousOnInterval A a b) (D R : ℝ) (φ : SpatialTest) :
    (∫ x, radialImpulse hab hA hac D R x φ ∂sphereLaw) = 0 := by
  simp only [radialImpulse,windowImpulse,LinearMap.coe_mk,AddHom.coe_mk,idealPath,zero_add,
    probe,scaledWrap,smul_smul,integral_const_mul]
  rw [flux_integral (r := fun t => D⁻¹ * ∫ r in a..t, A r) hac.intervalIntegrable_deriv.1
    (measurable_const.mul (continuous_distance hA a).measurable) φ,mul_zero]


theorem radialImpulse_continuous (hab : a ≤ b) (hA : Continuous A)
    (hac : AbsolutelyContinuousOnInterval A a b) (ha : A a = 0) (hb : A b = 0)
    (D R : ℝ) (φ : SpatialTest) :
    Continuous fun x => radialImpulse hab hA hac D R x φ := by
  simp only [radialImpulse, windowImpulse_stress hab _ hac ha hb,← integral_Icc_eq_integral_Ioc]
  apply continuous_const.mul
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  have hx : Continuous (fun p : UnitVector × ℝ => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun p : UnitVector × ℝ => (0:Torus) +
      scaledWrap D⁻¹ (idealPath a 0 p.1.val A p.2)) :=
    (continuous_const (y := (0:Torus))).add (wrap_continuous.comp ((continuous_const (y := D⁻¹)).smul
      ((continuous_const (y := (0:Vec))).add (((continuous_distance hA a).comp continuous_snd).smul hx))))
  refine ((hA.comp continuous_snd).pow 2).mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)
  exact (((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp hx).mul
    ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).continuous.comp hx)).mul
      ((stressEntry_smooth D φ i j).continuous.comp hy)


end CriticalNS.Directions

end Shard_SphereImpulse
