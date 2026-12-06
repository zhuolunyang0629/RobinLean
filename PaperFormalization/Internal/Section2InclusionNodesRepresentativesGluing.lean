module

public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Restrict

import Mathlib.Tactic.FinCases

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

theorem section2_separated_representatives_gluing : ∀ (n : ℕ) (β : ℝ≥0) (D : Fin 2 → 𝒪 n),
  (∃ η : ℝ, 0 < η ∧ ∀ x ∈ (D 0 : Set (𝔼 n)),
    ∀ y ∈ (D 1 : Set (𝔼 n)), η ≤ dist x y) →
  ∀ (u : 𝔼 n → ℝ) (v : Fin 2 → 𝔼 n → ℝ),
  (∀ i, ContinuousOn (v i) (closure (D i : Set (𝔼 n)))) →
  (∀ i, v i =ᵐ[volume.restrict (D i : Set (𝔼 n))] u) →
  ∃ w : 𝔼 n → ℝ,
    w =ᵐ[volume.restrict ((D 0 : Set (𝔼 n)) ∪ D 1)] u ∧
    ∀ i, Set.EqOn w (v i) (closure (D i : Set (𝔼 n))) ∧
      ContinuousOn w (closure (D i : Set (𝔼 n))) ∧
      Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) w =
        Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) (v i) := by
  classical
  intro n β D hgap u v hcont hEq
  obtain ⟨η, hη, hsep⟩ := hgap
  have hleft (y : 𝔼 n) (hy : y ∈ (D 1 : Set (𝔼 n))) :
      ∀ x ∈ closure (D 0 : Set (𝔼 n)), η ≤ dist x y := by
    have hclosed : IsClosed {x : 𝔼 n | η ≤ dist x y} :=
      isClosed_Ici.preimage (continuous_id.dist continuous_const)
    have hsub : (D 0 : Set (𝔼 n)) ⊆ {x : 𝔼 n | η ≤ dist x y} := by
      intro x hx
      exact hsep x hx y hy
    intro x hx
    exact closure_minimal hsub hclosed hx
  have hright (x : 𝔼 n) (hx : x ∈ closure (D 0 : Set (𝔼 n))) :
      ∀ y ∈ closure (D 1 : Set (𝔼 n)), η ≤ dist x y := by
    have hclosed : IsClosed {y : 𝔼 n | η ≤ dist x y} :=
      isClosed_Ici.preimage (continuous_const.dist continuous_id)
    have hsub : (D 1 : Set (𝔼 n)) ⊆ {y : 𝔼 n | η ≤ dist x y} := by
      intro y hy
      exact hleft y hy x hx
    intro y hy
    exact closure_minimal hsub hclosed hy
  have hdis : Disjoint (closure (D 0 : Set (𝔼 n))) (closure (D 1 : Set (𝔼 n))) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    have hxx := hright x hx0 x hx1
    have : η ≤ 0 := by simpa using hxx
    exact (not_le_of_gt hη) this
  let w : 𝔼 n → ℝ := fun x =>
    if x ∈ closure (D 0 : Set (𝔼 n)) then v 0 x
    else if x ∈ closure (D 1 : Set (𝔼 n)) then v 1 x else 0
  have hw (i : Fin 2) : Set.EqOn w (v i) (closure (D i : Set (𝔼 n))) := by
    fin_cases i
    · intro x hx
      change x ∈ closure (D 0 : Set (𝔼 n)) at hx
      simp [w, hx]
    · intro x hx
      change x ∈ closure (D 1 : Set (𝔼 n)) at hx
      have hx0 : x ∉ closure (D 0 : Set (𝔼 n)) := by
        intro hx0
        exact (Set.disjoint_left.mp hdis) hx0 hx
      simp [w, hx0, hx]
  have hAE0 : ∀ᵐ x ∂volume, x ∈ (D 0 : Set (𝔼 n)) → v 0 x = u x :=
    ae_imp_of_ae_restrict (hEq 0)
  have hAE1 : ∀ᵐ x ∂volume, x ∈ (D 1 : Set (𝔼 n)) → v 1 x = u x :=
    ae_imp_of_ae_restrict (hEq 1)
  have hAE : ∀ᵐ x ∂volume,
      (x ∈ (D 0 : Set (𝔼 n)) → v 0 x = u x) ∧
      (x ∈ (D 1 : Set (𝔼 n)) → v 1 x = u x) := by
    filter_upwards [hAE0, hAE1] with x hx0 hx1
    exact ⟨hx0, hx1⟩
  have hEqUnion : w =ᵐ[volume.restrict ((D 0 : Set (𝔼 n)) ∪ D 1)] u := by
    filter_upwards [ae_restrict_of_ae hAE,
      ae_restrict_mem (MeasurableSet.union (D 0).isOpen.measurableSet (D 1).isOpen.measurableSet)]
      with x hxgood hxunion
    rcases hxunion with hx0 | hx1
    · simp [w, subset_closure hx0, hxgood.1 hx0]
    · have hxcl := subset_closure hx1
      have hxnot : x ∉ closure (D 0 : Set (𝔼 n)) := by
        intro hx0
        exact (Set.disjoint_left.mp hdis) hx0 hxcl
      simp [w, hxnot, hxcl, hxgood.2 hx1]
  refine ⟨w, hEqUnion, ?_⟩
  intro i
  refine ⟨hw i, (hcont i).congr (fun x hx => hw i hx), ?_⟩
  unfold Section3.section3HolderSeminorm
  congr 1
  funext x
  exact hw i (subset_closure x.property)

end PaperFormalization.Internal

end
