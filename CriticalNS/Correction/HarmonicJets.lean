module

public import CriticalNS.Correction.HarmonicDirection
public import CriticalNS.Vortex.BogovskiiCoords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 将全部坐标导数移到固定核上。按逆序分部积分，常数仅用固定核第 k 阶导数的积分。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean

open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier Filter
open scoped RealInnerProductSpace ContDiff Topology


variable {f : Torus → ℝ} {K : Vec → ℝ} {x : Torus} {t M : ℝ}

theorem laplacian_partials_vanish (hf : SmoothScalar f)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0) (js : List Axis) :
    ∀ z, flatDist z x < t → laplacianX (partials js f) z = 0 := by
  induction js with
  | nil => exact h
  | cons j js ih =>
    rw [partials_cons,laplacian_partial (hf.partials js)]
    exact fun z hz => partial_vanish ih j hz

theorem dirs_last (K : Vec → ℝ) (l : List Vec) (v : Vec) :
    dirs (l ++ [v]) K = dirs l (dir v K) := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.cons_append,dirs_cons,ih,dirs_cons]

theorem mean_partials (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    (hf : SmoothScalar f) (js : List Axis) (t : ℝ) (x : Torus) :
    (-t)^js.length * mean K t (partials js f) x =
      mean (dirs (js.reverse.map axis) K) t f x := by
  induction js generalizing K with
  | nil => simp [dirs_nil]
  | cons j js ih =>
    rw [List.length_cons,pow_succ,mul_assoc,partials_cons,neg_mul,
      mean_partial hK hs (hf.partials js),neg_neg,
      List.reverse_cons,List.map_append,List.map_singleton,dirs_last]
    exact ih (contDiff_dir _ hK) (dir_compact hs _)

def jetMass (k : ℕ) := mass (iteratedFDeriv ℝ k weight)

theorem jetMass_nonneg (k : ℕ) : 0 ≤ jetMass k := integral_nonneg fun _ => norm_nonneg _

theorem mean_dirs_bound {l : List Vec} (hu : ∀ v ∈ l, ‖v‖ ≤ 1) (ht : 0 < t)
    (hb : ∀ z, flatDist z x ≤ t → ‖f z‖ ≤ M) :
    ‖mean (dirs l weight) t f x‖ ≤ jetMass l.length * M := by
  have hc : 0 ≤ M :=
    (norm_nonneg _).trans (hb x (by rw [flatDist_self]; exact ht.le))
  have hi : Integrable (iteratedFDeriv ℝ l.length weight) :=
    integrable_supported (weight_smooth.continuous_iteratedFDeriv (by simp)) ((tsupport_iteratedFDeriv_subset _).trans weight_tsupport.subset)
  rw [mean,jetMass,mass,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const M) (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · exact mul_le_mul (norm_dirs_unit weight_smooth hu y)
      (hb _ ((flatDist_scale x y ht.le).trans (mul_le_of_le_one_right ht.le hy)))
      (norm_nonneg _) (norm_nonneg _)
  · rw [zero_outside ((tsupport_dirs _ _).trans weight_tsupport.subset) hy,norm_zero,zero_mul]
    exact mul_nonneg (norm_nonneg _) hc

theorem harmonic_jets (hf : SmoothScalar f) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0)
    (hb : ∀ z, flatDist z x ≤ t → ‖f z‖ ≤ M) (js : List Axis) :
    t^js.length * ‖partials js f x‖ ≤ jetMass js.length * M := by
  have he := mean_partials weight_smooth weight_compact hf js t x
  rw [harmonic_mean (hf.partials js) ht (laplacian_partials_vanish hf h js)] at he
  have hu (v) (hv : v ∈ js.reverse.map axis) := axes_norm_le v (map_axes_mem _ v hv)
  have h' := mean_dirs_bound hu ht hb
  rw [← he,norm_mul,norm_pow,norm_neg,Real.norm_of_nonneg ht.le,
    List.length_map,List.length_reverse] at h'
  exact h'


end CriticalNS.HarmonicMean
