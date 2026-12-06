module

public import PaperFormalization.Internal.Section8StatementsSep

/-! # Section 8 statements: the variable inclusion Hölder estimate in the `C¹,β` setting

The proof of the separated estimate (`Section2SepRegularityCore` pattern) consumes the
`C¹,β` inclusion Hölder estimate `section2_preliminary_inclusion_holder_of_inputs`, whose only variable counterpart
(`s8_inclusion_holder_statement`) lives in the thick `C²,σ` two-inclusion geometry. The statement below is the copy of
`section2_inclusion_holder_statement` (rigid-motion placement, `C¹,β` inclusions `Bᵢ`, any `C¹,β` Lipschitz `Ω`) with
`γ ↦ γᵢ(x)` in class form, as the other separated-regularity contracts. Proof-free. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5 PaperFormalization.Section8

namespace PaperFormalization.Internal.A52

/-- Variable `C¹,β` inclusion Hölder estimate: the Hölder seminorm of `u₋` on each `Dᵢ` is at most `C/kᵢ·‖φ‖∞`, constant
after `(n, β, γ₀, Λ, B)`. Copy of `section2_inclusion_holder_statement` with `γ ↦ γᵢ(x)` (`0 < γᵢ`, `γ₀ ≤ γᵢ ≤ Λ`,
`Λ`-Lipschitz on `∂Dᵢ`, as BOND's 3rd and 5th conjuncts) and the variable Robin solution; inputs Dong–Li, Evans–Morrey
as antecedents (as `s8_inclusion_holder_statement`).

Why TRUE: `u₋|Dᵢ` solves the Neumann problem with flux `qᵢ = (u₊ − u₋)/(kᵢγᵢ)`, `∫qᵢ = 0`, `q ∈ L²`; by the `L∞` bound
(`‖u±‖∞ ≤ ‖φ‖∞`) and `γᵢ ≥ γ₀`, `‖qᵢ‖∞ ≤ 2/(kᵢγ₀)·‖φ‖∞`; the fixed-shape Neumann–Hölder estimate for the `C¹,β`
domain `Bᵢ` (Dong–Li + Evans–Morrey, `γ`-free) gives `[u₋]_β ≤ Aᵢ‖qᵢ‖∞`, hence `C = 2 max Aᵢ/γ₀`. Only `γᵢ ≥ γ₀` and
continuity (from the Lipschitz premise) are used; `Λ` enters only through the class hypotheses. -/
def s8_inclusion_holder_c1beta_statement : Prop :=
  dongli_thm26_identity_statement → section2_evans_morrey_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (γ₀ Λ : ℝ) (hγ₀ : 0 < γ₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i)),
  ∃ C : ℝ, 0 < C ∧ ∀
    (R : Fin 2 → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (a : Fin 2 → EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => R i x + a i) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD_domain : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))))
    (hgap : ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), η ≤ dist x y)
    (hΩ_c1β : section2_has_c1beta_boundary β Ω)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x)
    (hγ_bounds : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), γ₀ ≤ γ i x ∧ γ i x ≤ Λ)
    (hγ_lip : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), |γ i x - γ i y| ≤ Λ * dist x y)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hf_c1β : section2BoundaryC1BetaNorm β (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f < ⊤)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
    Section8.is_robin_variable_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u →
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      v =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)] (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      ∀ i : Fin 2, ContinuousOn v (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) ∧
        Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) v ≤
          ENNReal.ofReal (C / k i) * eLpNorm φ ∞
            ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
              (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))

end PaperFormalization.Internal.A52

end
