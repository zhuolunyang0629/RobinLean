module

public import PaperFormalization.Internal.GapDomainBasic

/-!
# Location and cases of the full-gap frontier

For continuous graphs, every frontier point satisfies the closed inequalities
and lies on the horizontal wall or on one of the two graphs. For source graphs
controlled only on the open ball, apply this to their continuous extensions.
-/

set_option autoImplicit false

public section
open PaperFormalization.Section3
namespace PaperFormalization.Internal

theorem section3_gap_frontier_cases {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, Continuous (h i))
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (section3GapSet Set.univ a Q ε R h 0 R)) :
    ‖(Q (x - a)).fst‖ ≤ R ∧
      -ε / 2 + h 1 (Q (x - a)).fst ≤ (Q (x - a)).snd ∧
      (Q (x - a)).snd ≤ ε / 2 + h 0 (Q (x - a)).fst ∧
      (‖(Q (x - a)).fst‖ = R ∨
        (Q (x - a)).snd = -ε / 2 + h 1 (Q (x - a)).fst ∨
        (Q (x - a)).snd = ε / 2 + h 0 (Q (x - a)).fst) := by
  let p := fun u : EuclideanSpace ℝ (Fin n) => (Q (u - a)).fst
  let v := fun u : EuclideanSpace ℝ (Fin n) => (Q (u - a)).snd
  have hp : Continuous p := (WithLp.continuous_fst 2 _ _).comp
    (Q.continuous.comp (continuous_id.sub continuous_const))
  have hv : Continuous v := (WithLp.continuous_snd 2 _ _).comp
    (Q.continuous.comp (continuous_id.sub continuous_const))
  let C := {u | ‖p u‖ ≤ R ∧ -ε / 2 + h 1 (p u) ≤ v u ∧ v u ≤ ε / 2 + h 0 (p u)}
  have hC : IsClosed C := (isClosed_le hp.norm continuous_const).inter
    ((isClosed_le (continuous_const.add ((hh 1).comp hp)) hv).inter
      (isClosed_le hv (continuous_const.add ((hh 0).comp hp))))
  have hsub : section3GapSet Set.univ a Q ε R h 0 R ⊆ C := by
    intro u hu
    exact ⟨hu.2.1.le, hu.2.2.1.le, hu.2.2.2.1.le⟩
  have hxC : x ∈ C := closure_minimal hsub hC hx.1
  have hopen := section3_gap_set_isOpen a Q ε R h (fun i => (hh i).continuousOn)
  have hxnot : x ∉ section3GapSet Set.univ a Q ε R h 0 R := by
    simpa only [hopen.interior_eq] using hx.2
  refine ⟨hxC.1, hxC.2.1, hxC.2.2, ?_⟩
  by_cases hr : ‖p x‖ = R
  · exact Or.inl hr
  by_cases hb : v x = -ε / 2 + h 1 (p x)
  · exact Or.inr (Or.inl hb)
  by_cases ht : v x = ε / 2 + h 0 (p x)
  · exact Or.inr (Or.inr ht)
  exfalso
  exact hxnot ⟨Set.mem_univ x, lt_of_le_of_ne hxC.1 hr,
    lt_of_le_of_ne hxC.2.1 (Ne.symm hb), lt_of_le_of_ne hxC.2.2 ht,
    by simpa only [sub_zero] using lt_of_le_of_ne hxC.1 hr⟩

end PaperFormalization.Internal
