module

public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3GraphGeometry

/-! # Section 5 (Lemma 5.5): statements of the gap Hölder bound and the patch amplitude

Proposition definitions (statements only): `gap_holder_of_weighted_gradient_statement` and
`patch_amplitude_statement`. The proofs live in `Section5UHGapHolder` and `Section5UHPatchAmplitude`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Hölder bound on the gap from a weighted gradient bound and a weighted amplitude bound,
with a constant independent of β and ε (no 1/β shell sum). -/
@[expose] def section5_gap_holder_of_weighted_gradient_statement : Prop :=
  ∀ (n : ℕ) (R c₁ c₂ : ℝ), 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (ε A c : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
  0 < ε → 0 ≤ A → Section3.section3_graph_geometry R c₁ c₂ h →
  let G := Section3.section3GapSet Set.univ a Q ε R h 0 (R / 2)
  DifferentiableOn ℝ v G →
  (∀ x ∈ G, ‖fderiv ℝ v x‖ ≤ A * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2)) →
  (∀ x ∈ G, |v x - c| ≤ A * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2)) →
  Section3.section3HolderSeminorm β (Section3.section3GapSet Set.univ a Q ε R h 0 (R / 4)) v ≤
    ENNReal.ofReal (C * A)

/-- Pointwise amplitude at a patch centre from the patch gradient bound and the averaged L²
amplitude on the doubled patch (thin legal scale). -/
@[expose] def section5_patch_amplitude_statement : Prop :=
  ∀ (n : ℕ) (R c₁ c₂ : ℝ), 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε c L m : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)),
  0 < ε → ε ≤ R ^ 2 / 16 → 0 ≤ L → 0 ≤ m → Section3.section3_graph_geometry R c₁ c₂ h →
  x₀ ∈ Section3.section3GapSet Set.univ a Q ε R h 0 (R / 2) →
  let ξ := (Q (x₀ - a)).fst
  let r := Section3.section3Scale ε ξ
  let N := Section3.section3GapSet Set.univ a Q ε R h ξ r
  let N₂ := Section3.section3GapSet Set.univ a Q ε R h ξ (2 * r)
  DifferentiableOn ℝ v N → (∀ x ∈ N, ‖fderiv ℝ v x‖ ≤ L) →
  Section3.section3AverageL2 N₂ (fun x => v x - c) ≤ ENNReal.ofReal m →
  |v x₀ - c| ≤ C * (m + r * L)

end PaperFormalization.Internal
