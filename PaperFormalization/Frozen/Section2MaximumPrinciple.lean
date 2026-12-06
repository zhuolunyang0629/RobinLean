module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.EReal.Basic
public import PaperFormalization.Frozen.Section2RobinSubsolution
import PaperFormalization.Providers.Section2MaximumPrinciple

/-! # Maximum principle -/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Section2

theorem maximum_principle
    (n : ℕ) (hn : 2 ≤ n)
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
    (γ : ℝ) (hγ : 0 < γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hu : is_robin_subsolution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u) :
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let M : EReal := sSup
    ((fun x : EuclideanSpace ℝ (Fin n) => (φ x : EReal)) ''
      frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))), (u.val.fst.fst x : EReal) ≤ M) ∧
    (∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))), (u.val.snd.fst x : EReal) ≤ M) := by exact Providers.maximum_principle_result n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap hΩ_domain hD_domain γ hγ k hk φ u hu

end PaperFormalization.Section2

end
