module

public import PaperFormalization.Internal.Section2MatrixVolume
public import PaperFormalization.Internal.Section2RegMorrey

/-! # Matrix Hölder estimate (GT 8.36 route): shape predicates for the matrix Hölder assembly

`section2_matrix_e1_grad_bound n p K N` is the gradient part of the fixed-shape Dong–Li conclusion
(`section2_fixed_shape_e1_volume`) for one shape `K`, exponent `p` and constant `N`;
`section2_matrix_morrey_bound n β K C` is the conclusion of `section2_morrey_from_evans` for one shape
`K` and constant `C`. Both are obtained from the Dong–Li and Morrey inputs (taken as premises). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The gradient part of the fixed-shape Dong–Li conclusion for one shape `K`, exponent `p` and constant `N`. -/
def section2_matrix_e1_grad_bound (n : ℕ) (p : ℝ) (K : 𝒪 n) (N : ℝ) : Prop :=
  ∀ (v : ↥(Sobolev.h1_subspace K)) (F : 𝔼 n → 𝔼 n) (g ℓ : 𝔼 n → ℝ),
  MemLp F (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) →
  MemLp g (ENNReal.ofReal (p * n / (p + n))) (volume.restrict (K : Set (𝔼 n))) →
  MemLp ℓ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (K : Set (𝔼 n)))) →
  (∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
    (∫ x, inner ℝ (v.val.snd x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
      (∫ x, inner ℝ (F x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) +
      (∫ x, g x * ψ x ∂volume.restrict (K : Set (𝔼 n))) +
      ∫ x, ℓ x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (K : Set (𝔼 n)))) →
  MemLp (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) ∧
  eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) ≤
    ENNReal.ofReal N * (eLpNorm F (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) +
      eLpNorm g (ENNReal.ofReal (p * n / (p + n))) (volume.restrict (K : Set (𝔼 n))) +
      eLpNorm ℓ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (K : Set (𝔼 n)))))

/-- The Morrey conclusion for one shape `K` and constant `C`, at `p = n/(1-β)`. -/
def section2_matrix_morrey_bound (n : ℕ) (β : ℝ≥0) (K : 𝒪 n) (C : ℝ) : Prop :=
  ∀ (u : 𝔼 n → ℝ) (g : 𝔼 n → 𝔼 n),
    Sobolev.has_weak_gradient_on K u g →
    MemLp u (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))) (volume.restrict (K : Set (𝔼 n))) →
    MemLp g (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))) (volume.restrict (K : Set (𝔼 n))) →
    ∃ v : 𝔼 n → ℝ,
      ContinuousOn v (closure (K : Set (𝔼 n))) ∧
      v =ᵐ[volume.restrict (K : Set (𝔼 n))] u ∧
      Section3.section3SupNorm (closure (K : Set (𝔼 n))) v +
        Section3.section3HolderSeminorm β (closure (K : Set (𝔼 n))) v ≤
      ENNReal.ofReal C *
        (eLpNorm u (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))) (volume.restrict (K : Set (𝔼 n))) +
         eLpNorm g (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))) (volume.restrict (K : Set (𝔼 n))))

/-- The fixed-shape Dong–Li estimate (gradient part) in predicate form. -/
theorem section2_matrix_e1_grad_bound_exists (hE1 : dongli_thm26_identity_statement)
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) {p : ℝ}
    (hp : (n : ℝ) / ((n : ℝ) - 1) < p) (hp2 : 2 ≤ p) (K : 𝒪 n)
    (hKb : Bornology.IsBounded (K : Set (𝔼 n))) (hKc : IsConnected (K : Set (𝔼 n)))
    (hK : Section2.section2_has_c1beta_boundary β K) :
    ∃ N : ℝ, 0 < N ∧ section2_matrix_e1_grad_bound n p K N := by
  obtain ⟨N, hN, hb⟩ := section2_fixed_shape_e1_volume hE1 n hn β hβ hβ1 p hp hp2 K hKb hKc hK
  refine ⟨N, hN, fun v F g ℓ hF hg hℓ hid => ?_⟩
  obtain ⟨-, h2, h3⟩ := hb v F g ℓ hF hg hℓ hid
  exact ⟨h2, le_trans le_add_self h3⟩

/-- The Morrey estimate (through `section2_morrey_from_evans`) in predicate form. -/
theorem section2_matrix_morrey_bound_exists (hE2 : section2_evans_morrey_statement)
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (K : 𝒪 n)
    (hKb : Bornology.IsBounded (K : Set (𝔼 n)))
    (hK : Section2.section2_has_c1beta_boundary β K) :
    ∃ C : ℝ, 0 < C ∧ section2_matrix_morrey_bound n β K C := by
  obtain ⟨C, hC, hb⟩ := section2_morrey_from_evans hE2 n hn β hβ hβ1 K hKb hK
  exact ⟨C, hC, fun u g => hb u g⟩

end PaperFormalization.Internal

end
