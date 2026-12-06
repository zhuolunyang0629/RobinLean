module

public import PaperFormalization.Internal.Section7LinearStatements
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section2BoundaryTrace

/-! # Section 7, Lemma 7.3: contracts for the sub-steps of the positivity step

`section7_linear_green_statement` (for the Lemma 7.3 configuration): the constant-field Green identities in `H¹`
for both phases, with the traces chosen in `section2_phase_geometry` and the surface
measures `σ W = H^{n-1}⌊∂W`. Definitions only. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter

namespace PaperFormalization.Internal

/-- **Green identities (configuration).** Green identities in `H¹` for the exterior `U` (normal `x/5` on `∂Ω`, `-(x - cᵢ)` on
`∂Dᵢ`) and for each inclusion `Dᵢ` (normal `x - cᵢ`); `x₁`-components only. -/
def section7_linear_green_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε), ε < 1 / 4 →
  let i₁ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let iₙ : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single iₙ (1 : ℝ)
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 5, Metric.isOpen_ball⟩
  let D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := fun i =>
    ⟨Metric.ball ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • eₙ) 1, Metric.isOpen_ball⟩
  ∀ (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance ⟨ε, hε, hgap_value⟩
  let Tplus := Section2.boundary_trace n hn U g.1.1 g.1.2
  let Tminus := Section2.boundary_trace n hn V g.2.1 g.2.2
  (∀ f : ↥(Sobolev.h1_subspace U), ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), (f.val.snd x) i₁ =
    (∫ x, (Tplus f : EuclideanSpace ℝ (Fin n) → ℝ) x * (x i₁ / 5) ∂σ Ω) -
      ∑ i : Fin 2, ∫ x, (Tplus f : EuclideanSpace ℝ (Fin n) → ℝ) x * x i₁ ∂σ (D i)) ∧
  (∀ (f : ↥(Sobolev.h1_subspace V)) (i : Fin 2), ∫ x in (D i : Set (EuclideanSpace ℝ (Fin n))), (f.val.snd x) i₁ =
    ∫ x, (Tminus f : EuclideanSpace ℝ (Fin n) → ℝ) x * x i₁ ∂σ (D i))

end PaperFormalization.Internal

end
