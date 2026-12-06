module

public import PaperFormalization.Frozen.Section5ReducedSolution
import PaperFormalization.Internal.TraceLocalityRestriction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.Algebra.Support

/-! # Restriction of a reduced solution on `B_{R₀}` to a smaller concentric ball (used in the sphere decay recurrences).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section5
/-- A reduced solution on `B_{R₀}` restricts to a reduced solution on `B_R`, `R ≤ R₀`, with the
same forcing and an a.e. equal scalar component. -/
theorem section5_reduced_solution_restrict_ball (d : ℕ) (R₀ R ε γ : ℝ) (hR : R ≤ R₀)
    (hε : 0 < ε) (hγ : 0 < γ)
    (u : ↥(Sobolev.h1_subspace
      (⟨ball (0 : EuclideanSpace ℝ (Fin d)) R₀, isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : section5_is_reduced_solution
      (⟨ball (0 : EuclideanSpace ℝ (Fin d)) R₀, isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ε 1 γ hε zero_lt_one hγ u F G) :
    ∃ w : ↥(Sobolev.h1_subspace
      (⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))),
      (w.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (ball 0 R)] u.val.fst ∧
      section5_is_reduced_solution
        (⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ε 1 γ hε zero_lt_one hγ w F G := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆ ball 0 R₀ := ball_subset_ball hR
  obtain ⟨Rm, -, hRm⟩ := exists_h1_restriction_clm
    (W := (⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    (Ω := (⟨ball (0 : EuclideanSpace ℝ (Fin d)) R₀, isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))) hsub
  obtain ⟨h1, h2⟩ := hRm u
  refine ⟨Rm u, h1, hu.1.mono_set hsub, hu.2.1.mono_set hsub, ?_⟩
  intro ψ hψ hcs hts
  have hts' : tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ := hts.trans hsub
  have hX := hu.2.2 ψ hψ hcs hts'
  obtain ⟨i1, i2, i3, i4, h5⟩ := hX
  have hle : volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤
      volume.restrict (ball 0 R₀) := Measure.restrict_mono_set volume hsub
  have hz : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ \ ball 0 R,
      ψ t = 0 ∧ fderiv ℝ ψ t = 0 := fun t ht =>
    ⟨image_eq_zero_of_notMem_tsupport (fun h => ht.2 (hts h)),
      fderiv_of_notMem_tsupport ℝ (fun h => ht.2 (hts h))⟩
  change Integrable _ (volume.restrict (ball 0 R)) ∧ Integrable _ (volume.restrict (ball 0 R)) ∧
    Integrable _ (volume.restrict (ball 0 R)) ∧ Integrable _ (volume.restrict (ball 0 R)) ∧
    (∫ t in ball 0 R, _) + (∫ t in ball 0 R, _) = 0
  change Integrable _ (volume.restrict (ball 0 R₀)) at i1 i2 i3 i4
  change (∫ t in ball 0 R₀, _) + (∫ t in ball 0 R₀, _) = 0 at h5
  have hzero1 : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ \ ball 0 R,
      (fderiv ℝ ψ t) ((ε + 1 * ‖t‖ ^ 2) • u.val.snd t - F t) = 0 := fun t ht => by
    simp [(hz t ht).2]
  have hzero2 : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ \ ball 0 R,
      (2 * γ⁻¹ * u.val.fst t + G t) * ψ t = 0 := fun t ht => by
    simp [(hz t ht).1]
  have e1 : (∫ t in ball 0 R, (fderiv ℝ ψ t) ((ε + 1 * ‖t‖ ^ 2) • (Rm u).val.snd t - F t)) =
      ∫ t in ball 0 R₀, (fderiv ℝ ψ t) ((ε + 1 * ‖t‖ ^ 2) • u.val.snd t - F t) :=
    (integral_congr_ae (by
      filter_upwards [h2] with t ht
      exact congrArg (fun y => (fderiv ℝ ψ t) ((ε + 1 * ‖t‖ ^ 2) • y - F t)) ht)).trans
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub hzero1).symm
  have e2 : (∫ t in ball 0 R, (2 * γ⁻¹ * (Rm u).val.fst t + G t) * ψ t) =
      ∫ t in ball 0 R₀, (2 * γ⁻¹ * u.val.fst t + G t) * ψ t :=
    (integral_congr_ae (by
      filter_upwards [h1] with t ht
      exact congrArg (fun y => (2 * γ⁻¹ * y + G t) * ψ t) ht)).trans
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub hzero2).symm
  refine ⟨(i1.mono_measure hle).congr ?_, i2.mono_measure hle, (i3.mono_measure hle).congr ?_,
    i4.mono_measure hle, (congrArg₂ (· + ·) e1 e2).trans h5⟩
  · filter_upwards [h2] with t ht
    exact congrArg (fun y => (fderiv ℝ ψ t) ((ε + 1 * ‖t‖ ^ 2) • y)) ht.symm
  · filter_upwards [h1] with t ht
    exact congrArg (fun y => (2 * γ⁻¹ * y) * ψ t) ht.symm

end PaperFormalization.Internal

end
