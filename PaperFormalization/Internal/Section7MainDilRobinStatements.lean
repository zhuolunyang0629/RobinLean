module

public import PaperFormalization.Internal.Section7MainStatementsUnit

/-! # The Robin dilation statement: split contracts

`section7_dilrobin_generic_statement`: the Robin weak form (`Section2.is_robin_solution`) of a general
configuration `(Ω, D)` is transported by the dilation `x ↦ μ x` (`μ > 0`) to the configuration `(Ω', D')` with
`Ω' = μ Ω`, `D' i = μ D i` (all proof binders of `(Ω', D')` supplied), bonding `μγ`, conductivities `k` unchanged,
and any datum `φ'` with `φ'(μ x) = μ φ(x)` `𝓗^{n-1}`-a.e. on `∂Ω`; the transported solution is `u' = μ u(·/μ)`.
Definitions only. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

/-- The Robin dilation statement (generic part). The Robin solution of `(Ω, D, γ, k, φ)` dilated by `μ > 0` is a Robin solution of
`(μΩ, μD, μγ, k, φ')` whenever `φ'(μ x) = μ φ(x)` on `∂Ω`. -/
def section7_dilrobin_generic_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ : ℝ), 0 < μ →
  ∀ (Ω Ω' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D D' : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (hΩ_bounded' : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz' : Geometry.has_lipschitz_boundary Ω')
    (hD_lipschitz' : ∀ i, Geometry.has_lipschitz_boundary (D' i))
    (hD_inside' : ∀ i, (D' i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω')
    (hclearance' : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D' 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D' 1,
      ∀ y ∈ frontier (Ω' : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap' : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D' 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D' 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  (Ω' : Set (EuclideanSpace ℝ (Fin n))) = (fun x => μ • x) '' (Ω : Set (EuclideanSpace ℝ (Fin n))) →
  (∀ i, (D' i : Set (EuclideanSpace ℝ (Fin n))) =
    (fun x => μ • x) '' (D i : Set (EuclideanSpace ℝ (Fin n)))) →
  ∀ (γ : ℝ) (hγ : 0 < γ) (hγ' : 0 < μ * γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (φ' : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω' : Set (EuclideanSpace ℝ (Fin n)))))),
  (∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))), φ' (μ • x) = μ * φ x) →
  ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap γ hγ k hk φ u →
  ∃ u' : ↥(Sobolev.piecewise_h1_subspace Ω' (D' 0) (D' 1)),
    Section2.is_robin_solution n hn Ω' D' hΩ_bounded' hΩ_lipschitz' hD_lipschitz'
      hD_inside' hclearance' hgap' (μ * γ) hγ' k hk φ' u' ∧
    ∀ᵐ x ∂volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)),
      u'.val.fst.fst (μ • x) = μ * u.val.fst.fst x

/-- The Robin dilation statement (generic part) from the `H¹`/trace dilation statement. -/
def section7_dilrobin_generic_of_transport_statement : Prop :=
  dilation_h1_trace_statement → section7_dilrobin_generic_statement

end PaperFormalization.Internal

end
