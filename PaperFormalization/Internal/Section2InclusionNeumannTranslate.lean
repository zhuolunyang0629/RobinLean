module

public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! # Inclusion Neumann `C¹,β` estimate, helpers: translates of a fixed inclusion; monotonicity of the boundary norms

For `D = B + c`: membership `p ∈ D ↔ p - c ∈ B`, frontier `x ∈ ∂D ↔ x - c ∈ ∂B`, boundedness, and
translation invariance of the frozen `section2_c1beta_boundary_character` (same `r`, `M`, frames and
graphs). The supremum norm and the Hölder seminorm of `Section3` are monotone in the set. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization.Section2 PaperFormalization.Section3

/-- Membership in the translate `D = B + c`. -/
theorem section2_inclusion_neumann_mem_translate {n : ℕ} {B D : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hD : D = (fun x => x + c) '' B)
    (p : EuclideanSpace ℝ (Fin n)) : p ∈ D ↔ p - c ∈ B := by
  subst hD
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa using hb
  · intro h
    exact ⟨p - c, h, sub_add_cancel p c⟩

/-- Frontier of the translate `D = B + c`. -/
theorem section2_inclusion_neumann_frontier_translate {n : ℕ}
    {B D : Set (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)}
    (hD : D = (fun x => x + c) '' B) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ frontier D ↔ x - c ∈ frontier B := by
  have hpre : D = (fun p => p - c) ⁻¹' B :=
    Set.ext fun p => section2_inclusion_neumann_mem_translate hD p
  have h := (Homeomorph.subRight c).preimage_frontier B
  rw [Homeomorph.coe_subRight] at h
  rw [hpre, ← h, Set.mem_preimage]

/-- The translate of a bounded set is bounded. -/
theorem section2_inclusion_neumann_bounded_translate {n : ℕ}
    {B D : Set (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)}
    (hD : D = (fun x => x + c) '' B) (hB : Bornology.IsBounded B) : Bornology.IsBounded D := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hB
  refine (Metric.isBounded_iff_subset_closedBall c).2 ⟨R, fun p hp => ?_⟩
  have := hR ((section2_inclusion_neumann_mem_translate hD p).1 hp)
  rw [Metric.mem_closedBall, dist_zero_right] at this
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact this

/-- The frozen `C¹,β` character is translation invariant (same `r`, `M`, frames and graphs). -/
theorem section2_inclusion_neumann_character_translate {n : ℕ} (β : ℝ≥0) (r M : ℝ)
    {B D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)}
    (hD : (D : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => x + c) '' (B : Set (EuclideanSpace ℝ (Fin n))))
    (h : section2_c1beta_boundary_character β r M B) :
    section2_c1beta_boundary_character β r M D := by
  obtain ⟨hr, hM, hch⟩ := h
  refine ⟨hr, hM, fun x hx => ?_⟩
  obtain ⟨Q, f, hf0, hfC, hfb, hg⟩ :=
    hch (x - c) ((section2_inclusion_neumann_frontier_translate hD x).1 hx)
  refine ⟨Q, f, hf0, hfC, hfb, fun y t hy ht => ?_⟩
  rw [section2_inclusion_neumann_mem_translate hD, ← hg y t hy ht, sub_add_eq_add_sub]

/-- The supremum norm is monotone in the set. -/
theorem section2_inclusion_neumann_supNorm_mono {d : ℕ}
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hST : S ⊆ T) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    section3SupNorm S f ≤ section3SupNorm T f := by
  unfold section3SupNorm
  exact iSup_le fun x => le_iSup_of_le (⟨x.1, hST x.2⟩ : T) le_rfl

/-- The Hölder seminorm is monotone in the set. -/
theorem section2_inclusion_neumann_holder_mono {d : ℕ} (β : ℝ≥0)
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hST : S ⊆ T) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    section3HolderSeminorm β S f ≤ section3HolderSeminorm β T f := by
  unfold section3HolderSeminorm eHolderNorm
  refine le_iInf₂ fun C hC => iInf₂_le C ?_
  intro x y
  exact hC ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩

end PaperFormalization.Internal

end
