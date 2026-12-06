module

public import PaperFormalization.Internal.Section2InclusionNeumannStatement
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace

/-! # The inclusion gradient assembly of Lemma 5.5 as a proposition

`inclusion_gradient_assembly_statement` is the statement of the inclusion gradient assembly.
Its premise `inclusion_neumann_c1beta_statement` (the fixed-exponent Neumann estimate) is the def of
`Section2InclusionNeumannStatement`, not redefined here. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- Inclusion-gradient assembly: the flux `(kᵢγ)⁻¹(u₊ − u₋)` on ∂Dᵢ is identified
with the continuous one-sided boundary values of `vPlus` and `vM` (`local_trace_continuous_statement`) and fed to the Neumann estimate applied to
`u₋ − const`. -/
def inclusion_gradient_assembly_statement : Prop :=
  inclusion_neumann_c1beta_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (σ β : ℝ≥0), 0 < β → β < 1 →
  ∀ (γ₀ k₀ : ℝ), 0 < γ₀ → 0 < k₀ →
  ∀ (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z)) →
  ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (c : Fin 2 → EuclideanSpace ℝ (Fin n))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  γ₀ ≤ γ → (∀ i, k₀ ≤ k i) →
  (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) = (fun x => x + c i) '' (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    γ hγ k hk φ u →
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  ∀ (K : ℝ) (vPlus vM : EuclideanSpace ℝ (Fin n) → ℝ), 0 ≤ K →
  (∀ i, ContinuousOn vPlus (U ∪ frontier (D i : Set (EuclideanSpace ℝ (Fin n))))) →
  vPlus =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ i, Section3.section3HolderNorm β (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) vPlus ≤
    ENNReal.ofReal K) →
  (∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n))))) →
  vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
    (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ i, Section3.section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) vM ≤ ENNReal.ofReal K) →
  (∀ i, Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) vM ≤ ENNReal.ofReal (K / k i)) →
  ∃ vMinus : EuclideanSpace ℝ (Fin n) → ℝ,
    vMinus =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
      (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    (∀ i, ContDiffOn ℝ 1 vMinus (D i : Set (EuclideanSpace ℝ (Fin n)))) ∧
    ∀ i, Section3.section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) +
      Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) ≤
        ENNReal.ofReal (C * (K / k i))

end PaperFormalization.Internal

end
