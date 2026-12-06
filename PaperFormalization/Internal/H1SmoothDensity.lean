module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
import PaperFormalization.Internal.SmoothH1Realization
import PaperFormalization.Internal.DomainSmoothApproximation
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Density of ambient smooth test functions in the adopted H¹ graph

The actual smooth-test realization has dense range for a bounded open set with
the adopted Lipschitz boundary predicate. Both restricted L² approximation
errors enter the inherited scalar-plus-gradient norm, while the representative
equations and exact smooth range characterization are retained.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal

/-- The inherited H¹ distance is the Euclidean product distance. -/
lemma dist_sq_h1_subspace_components
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v u : h1_subspace Ω) :
    dist v u ^ 2 = dist v.val.fst u.val.fst ^ 2 + dist v.val.snd u.val.snd ^ 2 := by
  calc
    dist v u ^ 2 = ‖v - u‖ ^ 2 := by rw [dist_eq_norm]
    _ = ‖v.val - u.val‖ ^ 2 := rfl
    _ = ‖v.val.fst - u.val.fst‖ ^ 2 +
        ‖v.val.snd - u.val.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
    _ = dist v.val.fst u.val.fst ^ 2 +
        dist v.val.snd u.val.snd ^ 2 := by simp only [dist_eq_norm]

/-- Representative identities transfer smooth approximation to density. -/
lemma denseRange_testFunction_h1_of_representatives
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω)
    (e : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        ℝ ⊤ →ₗ[ℝ] h1_subspace Ω)
    (hrepr : (∀ φ,
        ((e φ).val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ ∧
        ((e φ).val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] gradient φ)) :
    DenseRange e := by
  apply Metric.denseRange_iff.mpr
  intro u r hr
  have huweak : has_weak_gradient_on Ω u.val.fst u.val.snd := u.property
  obtain ⟨F, hF, hFcompact, -, -, hscalar, hvector⟩ :=
    exists_contDiff_compact_approx_of_has_lipschitz_boundary hΩ hboundary huweak
      (Lp.memLp u.val.fst) (Lp.memLp u.val.snd) (half_pos hr)
  let φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    ⟨F, hF, hFcompact, by simp⟩
  have hdist_scalar : dist (e φ).val.fst u.val.fst =
      (eLpNorm (fun z ↦ F z - u.val.fst z) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
    rw [Lp.dist_def]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_ae ((hrepr φ).1.sub Filter.EventuallyEq.rfl))
  have hdist_vector : dist (e φ).val.snd u.val.snd =
      (eLpNorm (fun z ↦ gradient F z - u.val.snd z) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
    rw [Lp.dist_def]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_ae ((hrepr φ).2.sub Filter.EventuallyEq.rfl))
  have hscalar_lt : dist (e φ).val.fst u.val.fst < r / 2 := by
    rw [hdist_scalar]
    exact hscalar
  have hvector_lt : dist (e φ).val.snd u.val.snd < r / 2 := by
    rw [hdist_vector]
    exact hvector
  have hdist_sq := dist_sq_h1_subspace_components (e φ) u
  have hscalar_sq : dist (e φ).val.fst u.val.fst ^ 2 < (r / 2) ^ 2 :=
    (sq_lt_sq₀ dist_nonneg (half_pos hr).le).mpr hscalar_lt
  have hvector_sq : dist (e φ).val.snd u.val.snd ^ 2 < (r / 2) ^ 2 :=
    (sq_lt_sq₀ dist_nonneg (half_pos hr).le).mpr hvector_lt
  have htotal_sq : dist (e φ) u ^ 2 < r ^ 2 := by
    rw [hdist_sq]
    nlinarith only [hscalar_sq, hvector_sq, sq_nonneg r]
  have htotal : dist (e φ) u < r := (sq_lt_sq₀ dist_nonneg hr.le).mp htotal_sq
  refine ⟨φ, ?_⟩
  rw [dist_comm]
  exact htotal

/-- On a bounded Lipschitz open set, an actual linear realization of whole-space
smooth test functions has both classical representative identities, exactly
the smooth compactly representable range, and dense range in the adopted H¹ norm. -/
theorem exists_denseRange_linearMap_testFunction_h1_subspace
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω) :
    ∃ e : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        ℝ ⊤ →ₗ[ℝ] h1_subspace Ω,
      (∀ φ,
        ((e φ).val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ ∧
        ((e φ).val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] gradient φ) ∧
      (∀ u : h1_subspace Ω,
        u ∈ LinearMap.range e ↔
          ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
            ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
            (u.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
              volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) ∧
      DenseRange e := by
  exact (exists_linearMap_testFunction_h1_subspace Ω).imp fun e he ↦
    ⟨he.1, he.2, denseRange_testFunction_h1_of_representatives hΩ hboundary e he.1⟩

end PaperFormalization.Internal

end
