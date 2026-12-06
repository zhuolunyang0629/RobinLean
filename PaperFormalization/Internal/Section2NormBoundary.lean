module

public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

open PaperFormalization.Section2

/-- Finiteness of the extension norm supplies an ambient extension arbitrarily close to the
infimum defining the boundary norm. -/
theorem section2_finite_extension : ∀
    (n : ℕ) (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ),
  section2BoundaryC1BetaNorm β S f < ⊤ →
  ∀ η : ℝ, 0 < η → ∃ (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ 1 F),
    Set.EqOn F f S ∧
    section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ <
      section2BoundaryC1BetaNorm β S f + ENNReal.ofReal η := by
  intro n β S f hfinite η hη
  let b := section2BoundaryC1BetaNorm β S f
  have hlt : b < b + ENNReal.ofReal η := by
    exact ENNReal.lt_add_right (ne_of_lt (by simpa [b] using hfinite))
      (ne_of_gt (ENNReal.ofReal_pos.mpr hη))
  have hex : ∃ (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ 1 F)
      (hEq : Set.EqOn F f S),
      section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ <
        b + ENNReal.ofReal η := by
    by_contra h
    have hall : b + ENNReal.ofReal η ≤ section2BoundaryC1BetaNorm β S f := by
      unfold section2BoundaryC1BetaNorm
      apply le_iInf
      intro F
      apply le_iInf
      intro hF
      apply le_iInf
      intro hEq
      exact le_of_not_gt (fun hlt => h ⟨F, hF, hEq, by simpa [b] using hlt⟩)
    exact (not_le_of_gt (by simpa [b] using hlt)) hall
  rcases hex with ⟨F, hF, hEq, hbound⟩
  exact ⟨F, hF, hEq, by simpa [b] using hbound⟩

/-- A uniformly bounded `C^{1,β}` graph character gives the local boundary definition. -/
theorem section2_character_boundary : ∀
    (n : ℕ) (β : ℝ≥0) (r M : ℝ)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  section2_c1beta_boundary_character β r M W → section2_has_c1beta_boundary β W := by
  intro n β r M W hchar
  rcases hchar with ⟨hr, hM, hcharts⟩
  intro x hx
  rcases hcharts x hx with ⟨Q, f, hf0, hfC1, hnorm, hgraph⟩
  have hsemi : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ f) ≤
      ENNReal.ofReal M := by
    calc
      _ ≤ Section3.section3SupNorm (Metric.ball 0 r) f +
          Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ f) +
          Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ f) := by
        simp [add_assoc, add_comm, add_left_comm]
      _ ≤ ENNReal.ofReal M := hnorm
  have hfin : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ f) < ⊤ :=
    lt_of_le_of_lt hsemi ENNReal.ofReal_lt_top
  have hmem : MemHolder β
      (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r => fderiv ℝ f y) := by
    exact eHolderNorm_lt_top.mp (by simpa [Section3.section3HolderSeminorm] using hfin)
  exact ⟨r, hr, Q, f, hf0, hfC1, hmem, hgraph⟩

end PaperFormalization.Internal

end
