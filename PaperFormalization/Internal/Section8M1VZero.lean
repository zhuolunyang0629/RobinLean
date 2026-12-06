module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section5MainNormalizeAux

/-! # Section 8, M1V: zero-datum case

If the boundary supremum `Aφ` vanishes then (LINF + `‖φ‖∞ ≤ Aφ`) the outer phase vanishes a.e. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section8 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- Variable-bonding analogue of `section5_norm_zero_plus`: from LINF. -/
theorem section8_m1v_zero_plus (hLINF : s8_linf_statement) (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD_domain : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))))
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x)
    (hcont : ∀ i, ContinuousOn (γ i) (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))))
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hsol : is_robin_variable_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))]
      (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (h0 : Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = 0) :
    (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))] 0 := by
  have hB4 := section5_ess_sup_le_sup n Ω φ f hf
  have hL := hLINF n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    hΩ_domain hD_domain γ hγ k hk φ u hcont hsol
  obtain ⟨hL1, -⟩ := hL
  have hz : eLpNorm (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∞ (volume.restrict
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))) = 0 :=
    le_antisymm (hL1.trans (hB4.trans h0.le)) zero_le
  exact (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 hz

end PaperFormalization.Internal

end
