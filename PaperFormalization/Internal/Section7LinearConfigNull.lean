module

public import PaperFormalization.Internal.Section7LinearSphere

/-! # Section 7, Lemma 7.3: null equators of the phase frontiers

For unit balls centred on `{x_j = 0}` inside `B_5(0)`: the frontiers of `B_5 \ closure (B_1(c₀) ∪ B_1(c₁))` and of
`B_1(c₀) ∪ B_1(c₁)` meet `{x_j = 0}` in `H^{n-1}`-null sets (hypothesis of the trace-of-the-cut lemma for the Lemma 7.3 phases). -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric

namespace PaperFormalization.Internal

/-- The frontier of a difference lies in the union of the frontiers. -/
theorem section7_linear_frontier_sdiff_subset {X : Type*} [TopologicalSpace X] (s t : Set X) :
    frontier (s \ t) ⊆ frontier s ∪ frontier t := by
  intro x hx
  rw [diff_eq] at hx
  rcases frontier_inter_subset s tᶜ hx with h | h
  · exact Or.inl h.1
  · rw [frontier_compl] at h
    exact Or.inr h.2

/-- The frontier of a union lies in the union of the frontiers. -/
theorem section7_linear_frontier_union_subset' {X : Type*} [TopologicalSpace X] (s t : Set X) :
    frontier (s ∪ t) ⊆ frontier s ∪ frontier t := by
  intro x hx
  rcases frontier_union_subset s t hx with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

/-- Null equators of the two phase frontiers. -/
theorem section7_linear_config_equator_null {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (c : Fin 2 → EuclideanSpace ℝ (Fin n)) (hc : ∀ i, c i j = 0) :
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
        (frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 5 \ closure (ball (c 0) 1 ∪ ball (c 1) 1)) ∩
          {x | x j = 0}) = 0 ∧
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
        (frontier (ball (c 0) 1 ∪ ball (c 1) 1) ∩ {x | x j = 0}) = 0 := by
  have hS : ∀ i, (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
      (sphere (c i) 1 ∩ {x | x j = 0}) = 0 := fun i => by
    have h := section7_linear_sphere_equator_null hn j (c i) 1
    rwa [hc i] at h
  have hS0 : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 5 ∩ {x | x j = 0}) = 0 := by
    have h := section7_linear_sphere_equator_null hn j (0 : EuclideanSpace ℝ (Fin n)) 5
    simpa using h
  have hV : frontier (ball (c 0) 1 ∪ ball (c 1) 1) ∩ {x : EuclideanSpace ℝ (Fin n) | x j = 0} ⊆
      (sphere (c 0) 1 ∩ {x | x j = 0}) ∪ (sphere (c 1) 1 ∩ {x | x j = 0}) := by
    rintro x ⟨hx, hx0⟩
    rcases section7_linear_frontier_union_subset' _ _ hx with h | h
    · rw [frontier_ball _ one_ne_zero] at h
      exact Or.inl ⟨h, hx0⟩
    · rw [frontier_ball _ one_ne_zero] at h
      exact Or.inr ⟨h, hx0⟩
  have hVnull := measure_mono_null hV (measure_union_null (hS 0) (hS 1))
  refine ⟨?_, hVnull⟩
  have hU : frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 5 \ closure (ball (c 0) 1 ∪ ball (c 1) 1)) ∩
      {x : EuclideanSpace ℝ (Fin n) | x j = 0} ⊆
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 5 ∩ {x | x j = 0}) ∪
        (frontier (ball (c 0) 1 ∪ ball (c 1) 1) ∩ {x | x j = 0}) := by
    rintro x ⟨hx, hx0⟩
    rcases section7_linear_frontier_sdiff_subset _ _ hx with h | h
    · rw [frontier_ball _ (by norm_num)] at h
      exact Or.inl ⟨h, hx0⟩
    · exact Or.inr ⟨frontier_closure_subset h, hx0⟩
  exact measure_mono_null hU (measure_union_null hS0 hVnull)

end PaperFormalization.Internal

end
