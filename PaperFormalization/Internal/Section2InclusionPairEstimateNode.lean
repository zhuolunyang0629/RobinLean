module

public import PaperFormalization.Internal.Section2InclusionPairEstimate
public import PaperFormalization.Internal.Section2InclusionNeumannHolder

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Section2 PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)
local notation "a32Surface" => RigidSigma

theorem section2_fixed_shape_pair_estimate :
  ∀
    (_hE1 : dongli_thm26_identity_statement)
    (_hE2 :
      let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
      let wpNorm := fun {n : ℕ} (W : TopologicalSpace.Opens (E n))
          (p : ENNReal) (u : E n → ℝ) (g : E n → E n) =>
        let μ := MeasureTheory.volume.restrict (W : Set (E n))
        if p = (⊤ : ENNReal) then MeasureTheory.eLpNorm u ⊤ μ +
          (Finset.univ.sum (fun i : Fin n => MeasureTheory.eLpNorm (fun x => g x i) ⊤ μ))
        else (MeasureTheory.eLpNorm u p μ ^ p.toReal +
          (Finset.univ.sum (fun i : Fin n => MeasureTheory.eLpNorm (fun x => g x i) p μ ^ p.toReal))) ^
            (1 / p.toReal)
      ∀ (n : ℕ), 0 < n → ∀ (p : ENNReal), (n : ENNReal) < p →
      ∀ (W : TopologicalSpace.Opens (E n)),
        Bornology.IsBounded (W : Set (E n)) → PaperFormalization.Geometry.evans_c1_boundary W →
        ∃ C : ℝ, 0 < C ∧
        ∀ (u : E n → ℝ) (g : E n → E n),
          PaperFormalization.Sobolev.has_weak_gradient_on W u g →
          MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (W : Set (E n))) →
          MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (W : Set (E n))) →
          ∃ v : E n → ℝ,
            Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict (W : Set (E n)))) v u ∧
            (⨆ x : W, ENNReal.ofReal |v x|) +
              eHolderNorm (if p = (⊤ : ENNReal) then 1 else Real.toNNReal (1 - (n : ℝ) / p.toReal))
                (fun x : W => v x) ≤ ENNReal.ofReal C * wpNorm W p u g)
    (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (B : Fin 2 → 𝒪 n),
    (∀ i, Bornology.IsBounded (B i : Set (𝔼 n))) →
    (∀ i, IsConnected (B i : Set (𝔼 n))) →
    (∀ i, section2_has_c1beta_boundary β (B i)) →
    ∃ A : Fin 2 → ℝ, (∀ i, 0 < A i) ∧
    ∀ (R : Fin 2 → 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : Fin 2 → 𝔼 n) (D : Fin 2 → 𝒪 n),
      (∀ i, (D i : Set (𝔼 n)) = (fun x => R i x + a i) '' (B i : Set (𝔼 n))) →
      ∀ (i : Fin 2) (u : ↥(Sobolev.h1_subspace (D i))) (q : 𝔼 n → ℝ),
        MemLp q ∞ (a32Surface (D i)) → (∫ x, q x ∂a32Surface (D i)) = 0 →
        (∀ ψ : dongli_smooth_tests n,
          (∫ x in (D i : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x)) =
            ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂a32Surface (D i)) →
        ∃ v : 𝔼 n → ℝ,
          ContinuousOn v (closure (D i : Set (𝔼 n))) ∧
          v =ᵐ[volume.restrict (D i : Set (𝔼 n))] (u.val.fst : 𝔼 n → ℝ) ∧
          Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) v ≤
            ENNReal.ofReal (A i) * eLpNorm q ∞ (a32Surface (D i)) :=
  section2_fixed_shape_pair_estimate_of_neumann_holder section2_fixed_shape_neumann_holder

end PaperFormalization.Internal

end
