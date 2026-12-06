module

public import PaperFormalization.Internal.Section5UHFinalSymThinStep
public import PaperFormalization.Internal.Section5UHStatementsB10B11
public import PaperFormalization.Internal.Section5UHSymThinAux
public import PaperFormalization.Internal.Section5UHInclusionNorms
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Lemma 5.5, symmetric thin step: named bodies

Names for the long bodies used by the symmetric thin step:

* `section5_uh_symthin_body`: the configuration body of `section5_uh_symmetric_thin_statement` (identical in the
  `3 ≤ n` and `n = 2` conjuncts), from `∀ (Q : …` to the conclusion, with `η β C γ hγ` as parameters;
* `section5_uh_symthin_a4s_body`: the body of `thin_plus_phase_symmetric_statement` after its `∃ β, …` head;
* `section5_uh_symthin_b10_prop`: the body of `section5_gap_holder_of_weighted_gradient_statement` after `∃ C`.

Each is unfolded by `isDefEq` at the use site. Also: `section5_uh_symthin_final_bound`
(sup plus lowered seminorm) and `section5_uh_symthin_diam` (a diameter bound `Dm ≥ 1` of a bounded set). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The configuration body of the symmetric thin step (both conjuncts), for fixed `η β C γ`. -/
def section5_uh_symthin_body (n : ℕ) (hn : 2 ≤ n) (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1)
    (μ R₀ k₀ c₁ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀) (M : Fin 2 → ℝ)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (η : ℝ) (β : ℝ≥0) (C γ : ℝ) (hγ : 0 < γ) : Prop :=
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hquadratic : section5_quadratic_gap hR₀ μ hμ σ hσ hσ_lt h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε) (hthin : ε < η)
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
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (hk_lower : ∀ i, k₀ ≤ k i),
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[SΩ] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hf_c11 : ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  ∀ j : Fin (n - 1),
  let refl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (x - a)).snd))
  (∀ x, x ∈ U ↔ refl x ∈ U) →
  (∀ᵐ x ∂volume.restrict U, u.val.fst.fst (refl x) = -u.val.fst.fst x) →
  (∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
    u.val.snd.fst (refl x) = -u.val.snd.fst x) →
  ∃ vPlus : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 1 vPlus U ∧
    vPlus =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    Section3.section3HolderNorm β
      (Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4)) vPlus ≤
        ENNReal.ofReal C * Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f

/-- The body of the symmetric thin plus-phase estimate after its `∃ β, …` head, for fixed `C γ β`. -/
def section5_uh_symthin_a4s_body (n : ℕ) (hn : 2 ≤ n) (R c₁ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ < 1) (C γ : ℝ) (β : ℝ≥0) : Prop :=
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
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ (fun i => (h i).val) g u →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
    |V x| ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) ∧
    ‖fderiv ℝ V x‖ ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2)

/-- The body of the weighted-gradient Hölder bound after `∃ C`, for a fixed constant `C`. -/
def section5_uh_symthin_b10_prop (n : ℕ) (R c₁ c₂ C : ℝ) : Prop :=
  ∀ (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (ε A c : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
  0 < ε → 0 ≤ A → Section3.section3_graph_geometry R c₁ c₂ h →
  let G := Section3.section3GapSet Set.univ a Q ε R h 0 (R / 2)
  DifferentiableOn ℝ v G →
  (∀ x ∈ G, ‖fderiv ℝ v x‖ ≤ A * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2)) →
  (∀ x ∈ G, |v x - c| ≤ A * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2)) →
  Section3.section3HolderSeminorm β (Section3.section3GapSet Set.univ a Q ε R h 0 (R / 4)) v ≤
    ENNReal.ofReal (C * A)

/-- The plus-phase `C^β` norm on `S` from the sup bound and a `C^{βγ}` seminorm bound on `S' ⊇ S`, `β ≤ βγ ≤ 1`,
inside a set of diameter `≤ Dm`, `1 ≤ Dm`. -/
theorem section5_uh_symthin_final_bound {n : ℕ} {S S' Ωs : Set (EuclideanSpace ℝ (Fin n))}
    (v : EuclideanSpace ℝ (Fin n) → ℝ) {β βγ : ℝ≥0} (hββγ : β ≤ βγ) (hβγ1 : βγ ≤ 1) {L K₀ Dm : ℝ}
    (hL : 0 ≤ L) (hK₀ : 0 ≤ K₀) (hDm1 : 1 ≤ Dm) (hSS' : S ⊆ S') (hSΩ : S ⊆ Ωs)
    (hdiam : ∀ x ∈ Ωs, ∀ y ∈ Ωs, ‖x - y‖ ≤ Dm) (habs : ∀ x ∈ S, |v x| ≤ K₀)
    (hsemi : section3HolderSeminorm βγ S' v ≤ ENNReal.ofReal (L * K₀)) :
    section3HolderNorm β S v ≤ ENNReal.ofReal (1 + Dm * L) * ENNReal.ofReal K₀ := by
  have hDm0 : 0 ≤ Dm := zero_le_one.trans hDm1
  have hp := section5_incl_pairs_of_holderSeminorm_le βγ S' v (L * K₀) (by positivity) hsemi
  have hsemiS : section3HolderSeminorm βγ S v ≤ ENNReal.ofReal (L * K₀) :=
    section5_incl_holderSeminorm_le_of_pairs βγ S v _ (by positivity) fun x hx y hy =>
      hp x (hSS' hx) y (hSS' hy)
  have hlow := section5_uh_symthin_seminorm_lower hββγ hβγ1 (by positivity) hDm1
    (fun x hx y hy => hdiam x (hSΩ hx) y (hSΩ hy)) hsemiS
  have hsup : section3SupNorm S v ≤ ENNReal.ofReal K₀ := by
    unfold section3SupNorm
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    exact habs x x.2
  rw [section3HolderNorm_eq_sum, ← ENNReal.ofReal_mul (by positivity)]
  calc section3SupNorm S v + section3HolderSeminorm β S v
      ≤ ENNReal.ofReal K₀ + ENNReal.ofReal (Dm * (L * K₀)) := add_le_add hsup hlow
    _ = ENNReal.ofReal ((1 + Dm * L) * K₀) := by
        rw [← ENNReal.ofReal_add hK₀ (by positivity)]
        congr 1
        ring

/-- A bounded set has a diameter bound `Dm ≥ 1`. -/
theorem section5_uh_symthin_diam {n : ℕ} {Ωs : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ωs) : ∃ Dm : ℝ, 1 ≤ Dm ∧ ∀ x ∈ Ωs, ∀ y ∈ Ωs, ‖x - y‖ ≤ Dm := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hΩ
  refine ⟨max 1 C, le_max_left _ _, fun x hx y hy => ?_⟩
  rw [← dist_eq_norm]
  exact (hC hx hy).trans (le_max_right _ _)

end PaperFormalization.Internal

end
