module

public import PaperFormalization.Internal.Section2NormBoundary
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
import Mathlib.Tactic.Positivity

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

open PaperFormalization.Section2

theorem section2_extension_continuity_sup : ∀
    (n : ℕ) (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ),
  section2BoundaryC1BetaNorm β S f < ⊤ →
  ContinuousOn f S ∧ Section3.section3SupNorm S f ≤ section2BoundaryC1BetaNorm β S f := by
  intro n β S f hfinite
  have hExt := section2_finite_extension n β S f hfinite 1 zero_lt_one
  rcases hExt with ⟨F, hF, hEq, _⟩
  constructor
  · exact hF.continuous.continuousOn.congr hEq.symm
  · unfold section2BoundaryC1BetaNorm
    apply le_iInf
    intro G
    apply le_iInf
    intro hG
    apply le_iInf
    intro hEqG
    have hsupRestrict : Section3.section3SupNorm S f ≤ Section3.section3SupNorm Set.univ G := by
      unfold Section3.section3SupNorm
      apply iSup_le
      intro x
      rw [← hEqG x.2]
      exact le_iSup
        (fun y : {y : EuclideanSpace ℝ (Fin n) // y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))} => ENNReal.ofReal ‖G y‖)
        ⟨x.1, trivial⟩
    have hsupNorm : Section3.section3SupNorm Set.univ G ≤
        section2C1BetaNorm β Set.univ ⟨G, fun x _ => hG.differentiable_one x⟩ := by
      rw [section2C1BetaNorm]
      calc
        Section3.section3SupNorm Set.univ G ≤
            Section3.section3SupNorm Set.univ G +
              Section3.section3SupNorm Set.univ (fderiv ℝ G) :=
          le_add_of_nonneg_right (by positivity)
        _ ≤ Section3.section3SupNorm Set.univ G +
              Section3.section3SupNorm Set.univ (fderiv ℝ G) +
              Section3.section3HolderSeminorm β Set.univ (fderiv ℝ G) :=
          le_add_of_nonneg_right (by positivity)
    exact hsupRestrict.trans hsupNorm

theorem section2_extension_infimum_passage : ∀
    (n : ℕ) (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A K : ℝ≥0∞),
  K < ⊤ → section2BoundaryC1BetaNorm β S f < ⊤ →
  (∀ (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ 1 F), Set.EqOn F f S →
    A ≤ K * section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩) →
  A ≤ K * section2BoundaryC1BetaNorm β S f := by
  intro n β S f A K hK hfinite hbound
  by_cases hK0 : K = 0
  · rcases section2_finite_extension n β S f hfinite 1 zero_lt_one with
      ⟨F, hF, hEq, _⟩
    simpa [hK0] using hbound F hF hEq
  · have hKtop : K ≠ ⊤ := ne_of_lt hK
    have hmul : K * section2BoundaryC1BetaNorm β S f =
        ⨅ (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ 1 F) (_ : Set.EqOn F f S),
          K * section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ := by
      unfold section2BoundaryC1BetaNorm
      simp only [ENNReal.mul_iInf_of_ne hK0 hKtop]
    have hall : A ≤
        ⨅ (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ 1 F) (_ : Set.EqOn F f S),
          K * section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ := by
      apply le_iInf
      intro F
      apply le_iInf
      intro hF
      apply le_iInf
      intro hEq
      exact hbound F hF hEq
    rw [hmul]
    exact hall

end PaperFormalization.Internal

end
