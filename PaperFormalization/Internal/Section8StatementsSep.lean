module

public import PaperFormalization.Internal.Section8StatementsGlobal
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Internal.Section2InclusionNeumannStatement
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Section 8 statements: separated / thick / inclusion-gradient contracts (class form)

`s8_separated_local_regularity_statement` and its Hölder companion `s8_separated_local_holder_statement`, and the sub-statements
`s8_thick_plus_phase_statement`, `s8_local_regularity_statement`, `s8_inclusion_gradient_statement` of the variable Lemma 5.5: copies of the constant-γ statements with `γ ↦ γᵢ(x)` and the positivity/bounds/Lipschitz premises on `γ|∂Dᵢ` (the 3rd and 5th conjuncts of the bonding statement), constants after `(γ₀, Λ)`; plus the corresponding `_of_nodes` forms.

Namespace `PaperFormalization.Internal.A52` (opened by the modules that prove these statements). Proof-free. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5 PaperFormalization.Section8

namespace PaperFormalization.Internal.A52

/-! ## Separated local regularity -/

/-- Variable separated local `C¹,β` regularity of the plus phase near one inclusion:
copy of `section2_separated_local_regularity_statement` with `γ ↦ γᵢ(x)` (the frozen variable Robin definition) and the positivity/bounds/Lipschitz
premises on `γ|∂Dᵢ` (the 3rd and 5th conjuncts of the bonding statement), constants after `(γ₀, Λ)`. Inputs: GT 8.36, Dong–Li, Evans–Morrey. -/
def s8_separated_local_regularity_statement : Prop :=
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (γ₀ Λ : ℝ) (hγ₀ : 0 < γ₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i))
    (r : ℝ) (hr : 0 < r),
  ∃ C : ℝ, 0 < C ∧ ∀
    (c : Fin 2 → EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => x + c i) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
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
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
    ∀ (i : Fin 2) (x₀ : EuclideanSpace ℝ (Fin n)),
    x₀ ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))) →
    Metric.ball x₀ (4 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    (∀ l : Fin 2, l ≠ i →
      Disjoint (Metric.ball x₀ (4 * r)) (closure (D l : Set (EuclideanSpace ℝ (Fin n))))) →
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ∀ x ∈ U ∩ Metric.ball x₀ r, DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v (U ∩ Metric.ball x₀ r) ∧
      v =ᵐ[volume.restrict (U ∩ Metric.ball x₀ r)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      section2C1BetaNorm β (U ∩ Metric.ball x₀ r) ⟨v, hv⟩ ≤
        ENNReal.ofReal (C * (1 + 1 / k i)) * eLpNorm φ ∞
          ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- Variable separated local `C^β` bound of the plus phase near one inclusion (through `‖φ‖∞`
only): copy of `section2_separated_local_holder_statement` with the substitution of `s8_separated_local_regularity_statement`. Inputs: GT 8.36, Dong–Li,
Evans–Morrey. -/
def s8_separated_local_holder_statement : Prop :=
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (γ₀ Λ : ℝ) (hγ₀ : 0 < γ₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i))
    (r : ℝ) (hr : 0 < r),
  ∃ C : ℝ, 0 < C ∧ ∀
    (c : Fin 2 → EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => x + c i) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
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
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x)
    (hγ_bounds : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), γ₀ ≤ γ i x ∧ γ i x ≤ Λ)
    (hγ_lip : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), |γ i x - γ i y| ≤ Λ * dist x y)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
    Section8.is_robin_variable_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u →
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
    ∀ (i : Fin 2) (x₀ : EuclideanSpace ℝ (Fin n)),
    x₀ ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))) →
    Metric.ball x₀ (4 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    (∀ l : Fin 2, l ≠ i →
      Disjoint (Metric.ball x₀ (4 * r)) (closure (D l : Set (EuclideanSpace ℝ (Fin n))))) →
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 v (U ∩ Metric.ball x₀ r) ∧
      v =ᵐ[volume.restrict (U ∩ Metric.ball x₀ r)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      Section3.section3HolderNorm β (U ∩ Metric.ball x₀ r) v ≤
        ENNReal.ofReal C * eLpNorm φ ∞
          ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-! ## Sub-statements of the variable Lemma 5.5 in class form -/

/-- Thick-gap plus-phase `C^β` bound on `Ω_{R₀/4}` for the variable problem: copy of
`thick_gap_plus_phase_statement` with `γ ↦ γᵢ(x)` (bounds/Lipschitz on `∂Dᵢ`, constants after `(γ₀, Λ)`; `γ` bound
after the placement), the inputs of `thick_gap_plus_phase_of_inputs_statement` as antecedents. Inputs: GT 8.36,
Dong–Li, Evans–Morrey. -/
def s8_thick_plus_phase_statement : Prop :=
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1)
    (μ R₀ k₀ c₁ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hk₀ : 0 < k₀) (hc₁ : 0 < c₁)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_c11 : Geometry.has_c11_boundary Ω)
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω),
  ∀ (γ₀ Λ : ℝ) (hγ₀ : 0 < γ₀),
  ∀ (η : ℝ), 0 < η → ∀ (β : ℝ≥0), 0 < β → β ≤ σ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hquadratic : section5_quadratic_gap hR₀ μ hμ σ hσ hσ_lt h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε) (hthick : η ≤ ε)
    (a : EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hclearance_one : ∃ ρ : ℝ, 1 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let U : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  ∀ (hgap_chart : Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆ U)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (hk_lower : ∀ i, k₀ ≤ k i)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x)
    (hγ_bounds : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), γ₀ ≤ γ i x ∧ γ i x ≤ Λ)
    (hγ_lip : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), |γ i x - γ i y| ≤ Λ * dist x y),
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[SΩ] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hf_c11 : ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section8.is_robin_variable_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  ∃ vPlus : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 1 vPlus U ∧
    vPlus =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    Section3.section3HolderNorm β
      (Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4)) vPlus ≤
        ENNReal.ofReal C * Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f

/-- Variable local regularity: `C¹,β` of the plus phase on `Nδ` minus the contact chart, bound
`C(1 + 1/k₀ + 1/k₁)‖φ‖∞`: copy of `section2_local_regularity_statement` with the substitution of `s8_separated_local_regularity_statement`, the
inputs of `section2_local_regularity_of_inputs_statement` as antecedents. Inputs: GT 8.36, Dong–Li, Evans–Morrey. -/
def s8_local_regularity_statement : Prop :=
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
    ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (γ₀ Λ : ℝ) (hγ₀ : 0 < γ₀)
    (R₀ : ℝ) (hR₀ : 0 < R₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i))
    (ρ₀ δ : ℝ) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ) (hδ_clearance : δ < ρ₀ / 2),
  ∃ C : ℝ, 0 < C ∧ ∀
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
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
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (hΩ_c1β : section2_has_c1beta_boundary β Ω)
    (hclearance_uniform : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ₀ ≤ dist x y)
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
      hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
    let U : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
    let Nδ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | Metric.infDist x ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) < δ}
    let S := Nδ \ Section3.section3GapSet U a Q ε R₀ h 0 (R₀ / 8)
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ∀ x ∈ U, DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v U ∧
      v =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      section2C1BetaNorm β S ⟨v, fun x hx => hv x hx.1.1⟩ ≤
        ENNReal.ofReal (C * (1 + 1 / k 0 + 1 / k 1)) * eLpNorm φ ∞
          ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- Variable inclusion-gradient assembly: copy of
`inclusion_gradient_assembly_statement` with `γ ↦ γᵢ(x)` (flux `(kᵢγᵢ)⁻¹(u₊ − u₋)` is `C^β` on `∂Dᵢ` by the product
rule with the Lipschitz premise; constants after `(γ₀, Λ, k₀)` and the shapes). Premise: `inclusion_neumann_c1beta_statement` (flux-generic, verbatim). -/
def s8_inclusion_gradient_statement : Prop :=
  inclusion_neumann_c1beta_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (σ β : ℝ≥0), 0 < β → β < 1 →
  ∀ (γ₀ Λ k₀ : ℝ), 0 < γ₀ → 0 < k₀ →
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
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  (∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), γ₀ ≤ γ i x ∧ γ i x ≤ Λ) →
  (∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))),
    ∀ y ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), |γ i x - γ i y| ≤ Λ * dist x y) →
  (∀ i, k₀ ≤ k i) →
  (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) = (fun x => x + c i) '' (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  Section8.is_robin_variable_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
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

/-! ## `_of_nodes` forms -/

/-- `s8_thick_plus_phase_statement` from `s8_separated_local_holder_statement` and `s8_linf_statement` (pattern `thick_gap_plus_phase_of_inputs`: separated Hölder estimate near faces, GT 8.36 interior). -/
def s8_thick_plus_phase_of_nodes_statement : Prop :=
  s8_separated_local_holder_statement → s8_linf_statement → s8_thick_plus_phase_statement

/-- `s8_thick_gap_statement` from `s8_separated_local_regularity_statement`, `s8_linf_statement`, `s8_bonding_faces_statement`, `s8_inclusion_holder_statement` (pattern `section5_thick_gap_gradient`). -/
def s8_thick_gap_of_nodes_statement : Prop :=
  s8_separated_local_regularity_statement → s8_linf_statement → s8_bonding_faces_statement →
    s8_inclusion_holder_statement → s8_thick_gap_statement

end PaperFormalization.Internal.A52

end
