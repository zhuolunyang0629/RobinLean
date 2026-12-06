module

public import PaperFormalization.Internal.Section8StatementsRoots
public import PaperFormalization.Internal.Section8StatementsSep
public import PaperFormalization.Internal.Section8StatementsIter
public import PaperFormalization.Internal.Section5MainStatements2

/-! # Section 8 statements: Section 5 level (variable Lemma 5.5, setup) and top compositions

`s8_uniform_holder_statement`, `s8_thin_setup_statement`, its sub-statements `s8_crude_weighted_statement` and `s8_thin_plus_phase_general_statement`,
the `_of_nodes` forms of these four, the unit statements `s8_symmetric_unit_of_nodes_statement`, `s8_general_unit_of_nodes_statement`,
the normalisations `s8_symmetric_of_unit_statement`, `s8_general_of_unit_statement` and the two input-list statements.

Namespace `PaperFormalization.Internal.A52` (opened by the modules that prove these statements). Proof-free. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5 PaperFormalization.Section8

namespace PaperFormalization.Internal.A52

/-! ## Section 5 level (variable Lemma 5.5, setup) -/

/-- Variable Lemma 5.5, general clause (the proof of Lemma 5.5 re-run with the variable Theorem 3.1, inclusion Hölder estimate and vertical bound; C after the reference bonding). Inputs: Proposition 5.1, Dong 2.7, GT 8.11, GT 8.36, Dong–Li, Evans–Morrey. -/
def s8_uniform_holder_statement : Prop :=
  section5_reduced_decay_statement → section3_dong27_laminate_statement →
  Internal.section5_a01_gt811_smooth_statement → GT836V12.gt836_variable_statement →
  dongli_thm26_identity_statement → section2_evans_morrey_statement →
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
  ∀ (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (g : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg_lower : ∀ i, ∀ y ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))), γ₀ ≤ g i y)
    (hg_c11 : ∀ i, ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 (g i) O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ (g i)) O),
  let γbar : ℝ := 2 / ((g 0 0)⁻¹ + (g 1 0)⁻¹)
  ∃ β : ℝ≥0, 0 < β ∧ β ≤ σ ∧ ∃ C : ℝ, 0 < C ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hquadratic : section5_quadratic_gap hR₀ μ hμ σ hσ hσ_lt h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε) (hε_small : ε < R₀ / 4)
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
    (hγ_ref : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))),
      γ i x = g i (x - a - (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))))
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x),
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[SΩ] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hf_c11 : ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  is_robin_variable_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  ∃ vPlus vMinus : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 1 vPlus U ∧
    vPlus =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    vMinus =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)] (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    (∀ i, ContDiffOn ℝ 1 vMinus (D i : Set (EuclideanSpace ℝ (Fin n)))) ∧
    let Aφ := Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f
    Section3.section3HolderNorm β
      (Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4)) vPlus ≤
        ENNReal.ofReal C * Aφ ∧
    ∀ i : Fin 2,
      Section3.section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) +
        Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) ≤
          ENNReal.ofReal (C / k i) * Aφ

/-- Thin regime, `sup|f| = 1`: variable Lemma 5.6 core (affine subtraction with Γ-weighted coefficients, reduced equation, package) + variable Lemma 5.5 + inclusion Hölder estimate + `L∞` bound + global-to-local + bonding; symmetric add-on. Inputs: all six. -/
def s8_thin_setup_statement : Prop :=
  section5_reduced_decay_statement → section3_dong27_laminate_statement →
  Internal.section5_a01_gt811_smooth_statement → GT836V12.gt836_variable_statement →
  dongli_thm26_identity_statement → section2_evans_morrey_statement →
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
  ∀ (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (g : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg_lower : ∀ i, ∀ y ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))), γ₀ ≤ g i y)
    (hg_c11 : ∀ i, ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 (g i) O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ (g i)) O),
  let γbar : ℝ := 2 / ((g 0 0)⁻¹ + (g 1 0)⁻¹)
  ∀ (θ : ℝ≥0), 0 < θ → θ < 1 →
  ∃ (β : ℝ≥0) (C₆ K : ℝ), 0 < β ∧ β ≤ σ ∧ 0 ≤ C₆ ∧ 0 ≤ K ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hquadratic : section5_quadratic_gap hR₀ μ hμ σ hσ hσ_lt h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε) (hε_small : ε < R₀ / 4) (hthin : ε ≤ R₀ ^ 2 / 16)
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
    (hγ_ref : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))),
      γ i x = g i (x - a - (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))))
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x),
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[SΩ] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hf_c11 : ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  is_robin_variable_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = 1 →
  ∃ vPlus : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 vPlus U ∧
    vPlus =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
  ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ∧
  let Γ := s8FacePull n a Q ε (fun i => (h i).val) γ
  ∃ (w : ↥(Sobolev.h1_subspace W)) (gd : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (A bN : ℝ) (bT : EuclideanSpace ℝ (Fin (n - 1))),
    s8LocalSol n hn W hb hl a Q ε R₀ Γ (fun i => (h i).val) gd w ∧
    s8FaceBonding R₀ γ₀ K Γ ∧
    ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) ∧
    V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) ∧
    (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
      vPlus x = V x + (A + inner ℝ bT (Q (x - a)).fst + bN * (Q (x - a)).snd)) ∧
    ‖bT‖ ≤ K ∧ |bN| ≤ K ∧
    (∀ i, gd i 0 = 0) ∧
    (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (gd i) ≤ ENNReal.ofReal K) ∧
    (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |gd i t - gd i t'| ≤ K * ‖t - t'‖) ∧
    s8Pkg n hn R₀ μ γbar ε β C₆ (C₆ * (1 / k 0 + 1 / k 1 + |bN|)) hμ hε a Q h W w Γ ∧
    (∀ j : Fin (n - 1),
      let refl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
        a + Q.symm (WithLp.toLp 2
          ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
            (Q (x - a)).snd))
      (∀ x, x ∈ U ↔ refl x ∈ U) →
      (∀ᵐ x ∂volume.restrict U, u.val.fst.fst (refl x) = -u.val.fst.fst x) →
      (∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        u.val.snd.fst (refl x) = -u.val.snd.fst x) →
      (∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), γ i (refl x) = γ i x) →
      A = 0 ∧ bN = 0 ∧
      (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
        (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) ∧
      (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), V (refl x) = -V x))

/-- Crude weighted producer at `s = 1/2` for the variable local problem: copy of
`reduced_data_bounds_statement` with `γ ↦ Γ` (`s8FaceBonding R γ₀ Λ Γ`, `s8LocalSol`), the reduced equation re-centred at
`γ̄ = 2/(Γ₀(0)⁻¹ + Γ₁(0)⁻¹)` with the extra term in the forcing (`|extra| ≤ (Λ/γ₀²)‖t‖K`, first order), output in the
`s8WeightedInput` shape (no shift). Input-free (the reduced equation enters through `s8_crude_weighted_of_nodes_statement`). -/
def s8_crude_weighted_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ₀ Λ μ R : ℝ) (σ θ σ' : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < γ₀ → 0 < σ' → σ' ≤ σ → σ' ≤ θ → (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧
  ∀ (ε : ℝ) (hε : 0 < ε) (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R),
  Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR μ hμ σ hσ hσ1 h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) =
    Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
  s8FaceBonding R γ₀ Λ Γ →
  s8LocalSol n hn W hb hl a Q ε R Γ (fun i => (h i).val) g u →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
    ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ))) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |g i t| ≤ K * ‖t‖ ^ (θ : ℝ)) →
  s8WeightedInput n μ R (2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹)) ε hμ hε (σ' : ℝ) (1 / 2) (C * K) a Q
    (fun i => (h i).val) V (fun _ => 0)

/-- Variable thin plus-phase amplitude and weighted gradient: copy of
`thin_plus_phase_general_statement` with `γ ↦ Γ` (`s8FaceBonding R γ₀ Λ Γ`, `s8LocalSol`), the reduced coefficient
`γ̄ = 2/(Γ₀(0)⁻¹ + Γ₁(0)⁻¹)` fixed before `β, C` (as `γ` there), Theorem 3.1 ↦ the variable Theorem 3.1 through its Dong 2.7 input.
Inputs: Proposition 5.1, Dong 2.7, GT 8.11. -/
def s8_thin_plus_phase_general_statement : Prop :=
  section5_reduced_decay_statement → section3_dong27_laminate_statement →
  Internal.section5_a01_gt811_smooth_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ₀ Λ μ R c₁ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < γ₀ → 0 < c₁ → 0 < θ → θ < 1 → (∀ i, 0 ≤ M i) →
  ∀ (γbar : ℝ), 0 < γbar →
  ∃ β : ℝ≥0, 0 < β ∧ β ≤ σ ∧ β ≤ θ ∧ ∃ C : ℝ, 0 < C ∧
  ∀ (ε : ℝ), 0 < ε → ε < R / 4 → ε ≤ R ^ 2 / 16 →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R),
  Section3.section3_graph_geometry R c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR μ hμ σ hσ hσ1 h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) =
    Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
  s8FaceBonding R γ₀ Λ Γ →
  γbar = 2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹) →
  s8LocalSol n hn W hb hl a Q ε R Γ (fun i => (h i).val) g u →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
  ∃ c₀ : ℝ, |c₀| ≤ K ∧
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
    |V x - c₀| ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) ∧
    ‖fderiv ℝ V x‖ ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2)

/-! ## `_of_nodes` contracts (provider-level compositions) -/

/-- `s8_crude_weighted_statement` from the variable reduced equation (pattern `section5_reduced_data_bounds`, dimensional reduction ↦ `s8_reduced_equation_statement`). -/
def s8_crude_weighted_of_nodes_statement : Prop :=
  s8_reduced_equation_statement → s8_crude_weighted_statement

/-- `s8_thin_plus_phase_general_statement` from `s8_local_estimates_statement`, `s8_grad_start_statement`, `s8_vertical_bound_statement`, `s8_crude_weighted_statement` (pattern `section5_thin_plus_phase_general_of_vertical` / `section5_tg_core`). -/
def s8_thin_plus_phase_general_of_nodes_statement : Prop :=
  s8_local_estimates_statement → s8_grad_start_statement → s8_vertical_bound_statement →
    s8_crude_weighted_statement → s8_thin_plus_phase_general_statement

/-- `s8_uniform_holder_statement` from its sub-statements. The statements used (variable Theorem 3.1, vertical bound, abstract general step, inclusion Hölder estimate, global-to-local, `L∞` bound, bonding, reduced equation, datum transfer, thick plus-phase) plus the
sub-statements of the general-clause route of `section5_uniform_holder_general_of_inputs`: crude weighted producer, gradient start, thin plus-phase (thin
branch), inclusion-gradient assembly, local regularity (face branch), affine bridge (affine subtraction). The flux-generic Neumann estimate enters through the GT 8.36 input
(proved `inclusion_neumann_c1beta_of_inputs`). -/
def s8_uniform_holder_of_nodes_statement : Prop :=
  s8_local_estimates_statement → s8_vertical_bound_statement → s8_step_general_statement →
    s8_inclusion_holder_statement → s8_global_to_local_statement → s8_linf_statement →
    s8_bonding_faces_statement → s8_reduced_equation_statement → s8_datum_transfer_statement →
    s8_thick_plus_phase_statement → s8_crude_weighted_statement → s8_grad_start_statement →
    s8_thin_plus_phase_general_statement → s8_inclusion_gradient_statement →
    s8_local_regularity_statement → s8_affine_bridge_statement → s8_uniform_holder_statement

/-- `s8_thin_setup_statement` from `s8_uniform_holder_statement`, `s8_inclusion_holder_statement`, `s8_reduced_equation_statement`, `s8_datum_transfer_statement`, `s8_affine_bridge_statement`, `s8_global_to_local_statement`, `s8_bonding_faces_statement`, `s8_linf_statement`. -/
def s8_thin_setup_of_nodes_statement : Prop :=
  s8_uniform_holder_statement → s8_inclusion_holder_statement → s8_reduced_equation_statement →
    s8_datum_transfer_statement → s8_affine_bridge_statement → s8_global_to_local_statement →
    s8_bonding_faces_statement → s8_linf_statement → s8_thin_setup_statement

/-- Unit form of Theorem 8.1. Thin: `s8_thin_setup_statement` (symmetric add-on) then `s8_iteration_symmetric_statement` / `s8_critical_symmetric_statement` by `μγ̄` (regimes of `alpha_regimes_statement`), affine gradient added back; thick (`ε > R₀²/16`): `s8_thick_gap_statement` with `η = R₀²/16`, representative from `s8_uniform_holder_statement`. -/
def s8_symmetric_unit_of_nodes_statement : Prop :=
  s8_thin_setup_statement → s8_iteration_symmetric_statement → s8_critical_symmetric_statement →
    s8_thick_gap_statement → s8_uniform_holder_statement → alpha_regimes_statement →
    section5_reduced_decay_statement → section3_dong27_laminate_statement →
    Internal.section5_a01_gt811_smooth_statement → GT836V12.gt836_variable_statement →
    dongli_thm26_identity_statement → section2_evans_morrey_statement →
    thm_variable_symmetric_unit_statement

/-- Unit form of Theorem 8.2. As the symmetric unit form with `s8_iteration_general_statement`; critical branch from the bounded estimate since `q < 1/2` (`R₀ ≤ 1`). -/
def s8_general_unit_of_nodes_statement : Prop :=
  s8_thin_setup_statement → s8_iteration_general_statement → s8_thick_gap_statement →
    s8_uniform_holder_statement → alpha_regimes_statement →
    section5_reduced_decay_statement → section3_dong27_laminate_statement →
    Internal.section5_a01_gt811_smooth_statement → GT836V12.gt836_variable_statement →
    dongli_thm26_identity_statement → section2_evans_morrey_statement →
    thm_variable_general_unit_statement

/-- Normalisation `φ ↦ φ/Aφ` for Theorem 8.1 (`s8_robin_variable_smul_statement`; `Aφ = 0` by the `L∞` bound, whose continuity premise on `γᵢ|∂Dᵢ` comes from bonding). -/
def s8_symmetric_of_unit_statement : Prop :=
  s8_bonding_faces_statement → s8_linf_statement → s8_robin_variable_smul_statement →
    thm_variable_symmetric_unit_statement → thm_variable_symmetric_statement

/-- Normalisation `φ ↦ φ/Aφ` for Theorem 8.2. -/
def s8_general_of_unit_statement : Prop :=
  s8_bonding_faces_statement → s8_linf_statement → s8_robin_variable_smul_statement →
    thm_variable_general_unit_statement → thm_variable_general_statement

/-! ## Input-list statements -/

/-- Theorem 8.1 conditional on Proposition 5.1 and the external inputs Dong 2.7, GT 8.11, GT 8.36, Dong–Li Thm 2.6, Evans–Morrey (GT 8.22, DYZ 6.2 enter through Proposition 5.1). -/
def thm_variable_symmetric_of_inputs_statement : Prop :=
  section5_reduced_decay_statement → section3_dong27_laminate_statement →
    Internal.section5_a01_gt811_smooth_statement → GT836V12.gt836_variable_statement →
    dongli_thm26_identity_statement → section2_evans_morrey_statement →
    thm_variable_symmetric_statement

/-- Theorem 8.2 conditional on the same list. -/
def thm_variable_general_of_inputs_statement : Prop :=
  section5_reduced_decay_statement → section3_dong27_laminate_statement →
    Internal.section5_a01_gt811_smooth_statement → GT836V12.gt836_variable_statement →
    dongli_thm26_identity_statement → section2_evans_morrey_statement →
    thm_variable_general_statement

end PaperFormalization.Internal.A52

end
