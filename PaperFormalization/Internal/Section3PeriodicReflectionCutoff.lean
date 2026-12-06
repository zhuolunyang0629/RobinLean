module

public import PaperFormalization.Internal.GT836ReflectionTests
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # One- and two-sided smooth cutoffs in the vertical coordinate, with derivative bounds. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section Cutoff

/-- One-dimensional cutoff `t ↦ smoothTransition((m+1) t − 1)`. -/
@[expose] noncomputable def section3ReflCut (m : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (((m : ℝ) + 1) * t - 1)

/-- Its derivative. -/
@[expose] noncomputable def section3ReflCutDeriv (m : ℕ) (t : ℝ) : ℝ :=
  deriv Real.smoothTransition (((m : ℝ) + 1) * t - 1) * ((m : ℝ) + 1)

theorem section3_refl_cut_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (section3ReflCut m) (section3ReflCutDeriv m t) t := by
  have ha : HasDerivAt (fun t : ℝ => ((m : ℝ) + 1) * t - 1) ((m : ℝ) + 1) t := by
    simpa using ((hasDerivAt_id t).const_mul ((m : ℝ) + 1)).sub_const 1
  exact ((Real.smoothTransition.contDiff : ContDiff ℝ 1 _).differentiable_one
    (((m : ℝ) + 1) * t - 1)).hasDerivAt.comp t ha

theorem section3_refl_cut_contDiff (m : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (section3ReflCut m) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => ((m : ℝ) + 1) * t - 1) := by
    fun_prop
  exact Real.smoothTransition.contDiff.comp h

theorem section3_refl_cut_range (m : ℕ) (t : ℝ) :
    0 ≤ section3ReflCut m t ∧ section3ReflCut m t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem section3_refl_cut_pos {m : ℕ} {t : ℝ} (h : section3ReflCut m t ≠ 0) :
    0 < ((m : ℝ) + 1) * t - 1 := by
  by_contra hc
  exact h (Real.smoothTransition.zero_of_nonpos (not_lt.mp hc))

theorem section3_refl_cutDeriv_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |section3ReflCutDeriv m t| * t ≤ 2 * C := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases hz : deriv Real.smoothTransition (((m : ℝ) + 1) * t - 1) = 0
  · simp only [section3ReflCutDeriv, hz, zero_mul, abs_zero]
    positivity
  have hlt : ((m : ℝ) + 1) * t ≤ 2 := by
    by_contra hc
    exact hz (gt836Reflection_transition_deriv_zero (Or.inr (by linarith)))
  have h1 := hb (((m : ℝ) + 1) * t - 1)
  rw [Real.norm_eq_abs] at h1
  calc |section3ReflCutDeriv m t| * t
      = |deriv Real.smoothTransition (((m : ℝ) + 1) * t - 1)| * (((m : ℝ) + 1) * t) := by
        rw [section3ReflCutDeriv, abs_mul, abs_of_pos hm]
        ring
    _ ≤ C * 2 := mul_le_mul h1 hlt (mul_nonneg hm.le ht) hC
    _ = 2 * C := by ring

theorem section3_refl_cut_eventually {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, section3ReflCut m t = 1 ∧ section3ReflCutDeriv m t = 0 := by
  have hT : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * t) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const ht
  filter_upwards [hT.eventually (eventually_ge_atTop 2)] with m hm
  have hh : 1 ≤ ((m : ℝ) + 1) * t - 1 := by linarith
  exact ⟨Real.smoothTransition.one_of_one_le hh, by
    rw [section3ReflCutDeriv, gt836Reflection_transition_deriv_zero (Or.inr hh), zero_mul]⟩

/-- Two-sided cutoff `s ↦ cut(r − s) cut(r + s)` vanishing near `|s| = r`. -/
@[expose] noncomputable def section3ReflBump (r : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  section3ReflCut m (r - s) * section3ReflCut m (r + s)

/-- Its derivative. -/
@[expose] noncomputable def section3ReflBumpDeriv (r : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  -(section3ReflCutDeriv m (r - s)) * section3ReflCut m (r + s) +
    section3ReflCut m (r - s) * section3ReflCutDeriv m (r + s)

theorem section3_refl_bump_hasDerivAt (r : ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (section3ReflBump r m) (section3ReflBumpDeriv r m s) s := by
  have h1 : HasDerivAt (fun s : ℝ => section3ReflCut m (r - s))
      (section3ReflCutDeriv m (r - s) * (-1)) s :=
    (section3_refl_cut_hasDerivAt m (r - s)).comp s ((hasDerivAt_id s).const_sub r)
  have h2 : HasDerivAt (fun s : ℝ => section3ReflCut m (r + s))
      (section3ReflCutDeriv m (r + s) * 1) s :=
    (section3_refl_cut_hasDerivAt m (r + s)).comp s ((hasDerivAt_id s).const_add r)
  exact (h1.mul h2).congr_deriv (by rw [section3ReflBumpDeriv]; ring)

theorem section3_refl_bump_contDiff (r : ℝ) (m : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (section3ReflBump r m) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => section3ReflCut m (r - s)) :=
    (section3_refl_cut_contDiff m).comp (by fun_prop)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => section3ReflCut m (r + s)) :=
    (section3_refl_cut_contDiff m).comp (by fun_prop)
  exact h1.mul h2

theorem section3_refl_bumpDeriv_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C) (r : ℝ) (m : ℕ) {s : ℝ} (hs : |s| < r) :
    |section3ReflBumpDeriv r m s| * (r - |s|) ≤ 4 * C := by
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  have hA := section3_refl_cutDeriv_bound hC hb m (t := r - s) (by linarith)
  have hB := section3_refl_cutDeriv_bound hC hb m (t := r + s) (by linarith)
  obtain ⟨c1, c1'⟩ := section3_refl_cut_range m (r - s)
  obtain ⟨c2, c2'⟩ := section3_refl_cut_range m (r + s)
  have hle1 : r - |s| ≤ r - s := by linarith [le_abs_self s]
  have hle2 : r - |s| ≤ r + s := by linarith [neg_abs_le s]
  have hnn : 0 ≤ r - |s| := by linarith
  have habs : |section3ReflBumpDeriv r m s| ≤
      |section3ReflCutDeriv m (r - s)| + |section3ReflCutDeriv m (r + s)| := by
    rw [section3ReflBumpDeriv]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_of_nonneg c2]
      exact mul_le_of_le_one_right (abs_nonneg _) c2'
    · rw [abs_mul, abs_of_nonneg c1]
      exact mul_le_of_le_one_left (abs_nonneg _) c1'
  calc |section3ReflBumpDeriv r m s| * (r - |s|)
      ≤ (|section3ReflCutDeriv m (r - s)| + |section3ReflCutDeriv m (r + s)|) * (r - |s|) :=
        mul_le_mul_of_nonneg_right habs hnn
    _ ≤ |section3ReflCutDeriv m (r - s)| * (r - s) +
        |section3ReflCutDeriv m (r + s)| * (r + s) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hle1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hle2 (abs_nonneg _))
    _ ≤ 2 * C + 2 * C := add_le_add hA hB
    _ = 4 * C := by ring

theorem section3_refl_bump_eventually {r s : ℝ} (hs : |s| < r) :
    ∀ᶠ m : ℕ in atTop, section3ReflBump r m s = 1 ∧ section3ReflBumpDeriv r m s = 0 := by
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  filter_upwards [section3_refl_cut_eventually (t := r - s) (by linarith),
    section3_refl_cut_eventually (t := r + s) (by linarith)] with m h1 h2
  simp only [section3ReflBump, section3ReflBumpDeriv, h1.1, h1.2, h2.1, h2.2]
  norm_num

theorem section3_refl_bump_support {r : ℝ} {m : ℕ} {s : ℝ} (h : section3ReflBump r m s ≠ 0) :
    1 ≤ ((m : ℝ) + 1) * (r - s) ∧ 1 ≤ ((m : ℝ) + 1) * (r + s) := by
  have h1 : section3ReflCut m (r - s) ≠ 0 := left_ne_zero_of_mul h
  have h2 : section3ReflCut m (r + s) ≠ 0 := right_ne_zero_of_mul h
  have := section3_refl_cut_pos h1
  have := section3_refl_cut_pos h2
  constructor <;> linarith

theorem section3_refl_cutDeriv_continuous (m : ℕ) : Continuous (section3ReflCutDeriv m) :=
  ((contDiff_one_iff_deriv.mp (Real.smoothTransition.contDiff : ContDiff ℝ 1 _)).2.comp
    ((continuous_const.mul continuous_id).sub continuous_const)).mul continuous_const

theorem section3_refl_bumpDeriv_continuous (r : ℝ) (m : ℕ) :
    Continuous (section3ReflBumpDeriv r m) := by
  have h1 := section3_refl_cutDeriv_continuous m
  have h2 := (section3_refl_cut_contDiff m).continuous
  exact ((h1.comp (continuous_const.sub continuous_id)).neg.mul
    (h2.comp (continuous_const.add continuous_id))).add
    ((h2.comp (continuous_const.sub continuous_id)).mul
      (h1.comp (continuous_const.add continuous_id)))

end Cutoff

end PaperFormalization.Internal
