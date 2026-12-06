module

public import PaperFormalization.Internal.Section7LinearNodeStatements
public import PaperFormalization.Internal.Section7LinearReflBasic
public import PaperFormalization.Internal.GT836ReflectionTests
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Section 7, Lemma 7.3: zero extension across `{x_j = 0}`

For an a.e. odd `f` with weak gradient `G` on a reflection-invariant open set `W`, the cut `1_{x_j>0} f`
has weak gradient `1_{x_j>0} G`. Testing with `χ_m φ` and `χ_m (φ ∘ R)` (normal cutoffs `χ_m`) and letting
`m → ∞` (the cutoff error is bounded because `φ - φ ∘ R = O(x_j)`) gives `∫_{x_j>0} (K + K') = 0`; the
change of variables `x ↦ R x` and oddness turn `∫_{x_j>0} K'` into `-∫_{x_j<0} K`; with `∫ K = 0` this
forces `∫_{x_j>0} K = 0`. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- The reflected test function `φ ∘ R` on an invariant open set. -/
@[expose] noncomputable def section7LinearReflTest {n : ℕ} (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (W : Set (EuclideanSpace ℝ (Fin n))))
    (φ : TestFunction W ℝ ⊤) : TestFunction W ℝ ⊤ :=
  ⟨fun x => φ (gt836ReflectionIsometry j x),
    φ.contDiff.comp (gt836ReflectionIsometry j).contDiff,
    φ.hasCompactSupport.comp_homeomorph (gt836ReflectionIsometry j).toHomeomorph, fun x hx =>
      (hWR x).1 (φ.tsupport_subset
        ((tsupport_comp_subset_preimage φ (gt836ReflectionIsometry j).continuous) hx))⟩

/-- The normal cutoff of a test function. -/
@[expose] noncomputable def section7LinearCutTest {n : ℕ} (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (m : ℕ) (φ : TestFunction W ℝ ⊤) :
    TestFunction W ℝ ⊤ :=
  ⟨fun x => gt836ReflectionCutoff j m x * φ x, (gt836ReflectionCutoff_contDiff j m).mul φ.contDiff,
    φ.hasCompactSupport.mul_left, fun _ hx => φ.tsupport_subset (tsupport_mul_subset_right hx)⟩

/-- On the closed lower half space the normal cutoff and its slope vanish. -/
theorem section7_linear_cutoff_nonpos {n : ℕ} (j : Fin n) (m : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x j ≤ 0) :
    gt836ReflectionCutoff j m x = 0 ∧ gt836ReflectionCutoffSlope j m x = 0 := by
  have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have ht : ((m : ℝ) + 1) * x j - 1 ≤ 0 := by nlinarith
  refine ⟨Real.smoothTransition.zero_of_nonpos ht, ?_⟩
  unfold gt836ReflectionCutoffSlope
  rw [gt836Reflection_transition_deriv_zero (Or.inl ht), zero_mul]

/-- The fderiv of a cut test in direction `w`. -/
theorem section7_linear_cut_fderiv {n : ℕ} (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (m : ℕ) (φ : TestFunction W ℝ ⊤)
    (x w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (section7LinearCutTest j m φ) x w =
      gt836ReflectionCutoffSlope j m x * w j * φ x +
        gt836ReflectionCutoff j m x * fderiv ℝ φ x w := by
  change fderiv ℝ (fun y => gt836ReflectionCutoff j m y * φ y) x w = _
  rw [fderiv_fun_mul ((gt836ReflectionCutoff_contDiff j m).differentiable (by simp) x)
    (φ.contDiff.differentiable (by simp) x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    gt836ReflectionCutoff_fderiv, smul_eq_mul]
  ring

end PaperFormalization.Internal

end
