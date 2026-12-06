module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Normed.Module.Basic

/-! # Reduction of the boundary supremum to a real upper bound -/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

theorem section2_ereal_cases {X α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (f : α → ℝ) (g : β → ℝ) (φ : X → ℝ) (S : Set X)
    (hS : S.Nonempty)
    (h : ∀ m : ℝ, (∀ x ∈ S, φ x ≤ m) → (∀ᵐ x ∂μ, f x ≤ m) ∧ ∀ᵐ x ∂ν, g x ≤ m) :
    (∀ᵐ x ∂μ, (f x : EReal) ≤ sSup ((fun x => (φ x : EReal)) '' S)) ∧
      ∀ᵐ x ∂ν, (g x : EReal) ≤ sSup ((fun x => (φ x : EReal)) '' S) := by
  generalize hM : sSup ((fun x => (φ x : EReal)) '' S) = M
  induction M using EReal.rec with
  | bot =>
      exfalso
      obtain ⟨x, hx⟩ := hS
      have := (sSup_eq_bot.mp hM) _ ⟨x, hx, rfl⟩
      exact EReal.coe_ne_bot _ this
  | top => exact ⟨Filter.Eventually.of_forall fun _ => le_top, Filter.Eventually.of_forall fun _ => le_top⟩
  | coe m =>
      have hb : ∀ x ∈ S, φ x ≤ m := fun x hx => by
        have : ((φ x : ℝ) : EReal) ≤ sSup ((fun x => (φ x : EReal)) '' S) :=
          le_sSup ⟨x, hx, rfl⟩
        rw [hM] at this
        exact EReal.coe_le_coe_iff.mp this
      obtain ⟨h1, h2⟩ := h m hb
      exact ⟨h1.mono fun x hx => EReal.coe_le_coe_iff.mpr hx,
        h2.mono fun x hx => EReal.coe_le_coe_iff.mpr hx⟩

theorem section2_frontier_nonempty (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hclopen : IsClopen (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    isClopen_iff_frontier_eq_empty.mpr hne
  have : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩⟩
  have huniv : (Ω : Set (EuclideanSpace ℝ (Fin n))) = Set.univ :=
    hclopen.eq_univ hΩ_domain.nonempty
  rw [huniv] at hΩ_bounded
  exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) hΩ_bounded

end PaperFormalization.Internal

end
