module

public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section3DatumPatch
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section3Mean
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Statements of the patch amplitude estimate (`patch_l2_from_sphere_decay_statement`), of Theorem 3.1 for a given
global representative (`s3_global_representative_statement`), and of the premise
`section3_local_estimates_statement` (the statement of Theorem 3.1 with its binders turned into `∀`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Statement of Theorem 3.1 (`Frozen/Section3LocalEstimates.lean`, binders turned into ∀), a premise. -/
@[expose] def section3_local_estimates_statement : Prop :=
    ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0)
    (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (γ₀ R c₁ c₂ : ℝ)
    (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂),
  ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ γ : ℝ, γ₀ ≤ γ →
      ∃ C₂ : ℝ, 0 < C₂ ∧
        ∀ (ε : ℝ), 0 < ε → ε < R / 4 →
          ∀ (a : EuclideanSpace ℝ (Fin n))
            (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
              WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
            (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
            section3_graph_geometry R c₁ c₂ h →
            ∃ W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)),
              (W : Set (EuclideanSpace ℝ (Fin n))) =
                section3GapSet Set.univ a Q ε R h 0 R ∧
              ∃ hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))),
                ∃ hl : Geometry.has_lipschitz_boundary W,
                  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
                    (u : ↥(Sobolev.h1_subspace W)),
                    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
                    section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
                    ∀ x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n)))
                      a Q ε R h 0 (R / 2),
                      let ξ := (Q (x₀ - a)).fst
                      let r := section3Scale ε ξ
                      ‖ξ‖ + 2 * r ≤ R →
                      let N := section3GapSet (W : Set (EuclideanSpace ℝ (Fin n)))
                        a Q ε R h ξ r
                      let N₂ := section3GapSet (W : Set (EuclideanSpace ℝ (Fin n)))
                        a Q ε R h ξ (2 * r)
                      let S := section3DatumPatch R ξ (4 * r)
                      let G := section3HolderSeminorm β S (g 0) +
                        section3HolderSeminorm β S (g 1)
                      let J := ENNReal.ofReal (r * |g 0 0 - g 1 0|)
                      let eₙ := Q.symm
                        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))
                      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
                        ContDiffOn ℝ 1 v N₂ ∧
                        v =ᵐ[volume.restrict N₂] u.val.fst ∧
                        let L := ENNReal.ofReal r * section3SupNorm N (fderiv ℝ v) +
                          ENNReal.ofReal (r ^ (1 + (β : ℝ))) *
                            section3HolderSeminorm β N (fderiv ℝ v)
                        L ≤ ENNReal.ofReal C₁ *
                          (section3AverageL2 N₂ (fun x => u.val.fst x - (g 0 0 + g 1 0) / 2) +
                            J + ENNReal.ofReal (r ^ (β : ℝ)) * G) ∧
                        L ≤ ENNReal.ofReal C₂ *
                          (section3AverageL2 N₂
                              (fun x => u.val.fst x - section3Mean N₂ u.val.fst) +
                            J + ENNReal.ofReal (r ^ (β : ℝ)) * G +
                            ENNReal.ofReal r *
                              section3SupNorm N₂ (fun x => fderiv ℝ v x eₙ))

/-- Patch L² amplitude from all-radius sphere decay of the reduced function plus a vertical
deviation bound (sphere-to-ball comparison and change of variables through the flattening map `X` of Section 4). -/
@[expose] def patch_l2_from_sphere_decay_statement : Prop :=
  ∀ (n : ℕ) (hd : 1 ≤ n - 1) (R c₁ c₂ : ℝ), 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ≥0), β ≤ 1 →
  ∀ (ε A L c₀ : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  0 < ε → ε ≤ R ^ 2 / 16 → 0 ≤ A → 0 ≤ L → Section3.section3_graph_geometry R c₁ c₂ h →
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + h 0 t - h 1 t
  let X : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin n) := fun t z =>
    a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t + δ t * (z + ε) / (2 * ε)))
  ContinuousOn V (Section3.section3GapSet Set.univ a Q ε R h 0 R) →
  ContinuousOn v (Metric.ball 0 (R / 4)) →
  (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 4), ∀ z ∈ Set.Ioo (-ε) ε,
    |V (X t z) - v t| ≤ L * (ε + ‖t‖ ^ 2) ^ ((β : ℝ) / 2)) →
  (∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 4 →
    eLpNorm (fun t => v t - c₀) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤
      ENNReal.ofReal (A * (ε + ρ ^ 2) ^ ((β : ℝ) / 2))) →
  ∀ x₀ ∈ Section3.section3GapSet Set.univ a Q ε R h 0 (R / 16),
    let ξ := (Q (x₀ - a)).fst
    let r := Section3.section3Scale ε ξ
    Section3.section3AverageL2 (Section3.section3GapSet Set.univ a Q ε R h ξ (2 * r)) (fun x => V x - c₀) ≤
      ENNReal.ofReal (C * (A + L) * r ^ (β : ℝ))

/-- Theorem 3.1 for a given global C¹ representative (a corollary of Theorem 3.1). -/
@[expose] def s3_global_representative_statement : Prop :=
  section3_local_estimates_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (γ₀ R c₁ c₂ : ℝ), 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ γ : ℝ, γ₀ ≤ γ → ∃ C₂ : ℝ, 0 < C₂ ∧
  ∀ (ε : ℝ), 0 < ε → ε < R / 4 →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  Section3.section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ),
  (∀ i, Section3.section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  ∀ x₀ ∈ Section3.section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h 0 (R / 2),
    let ξ := (Q (x₀ - a)).fst
    let r := Section3.section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let N := Section3.section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ r
    let N₂ := Section3.section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ (2 * r)
    let S := Section3.section3DatumPatch R ξ (4 * r)
    let G := Section3.section3HolderSeminorm β S (g 0) + Section3.section3HolderSeminorm β S (g 1)
    let J := ENNReal.ofReal (r * |g 0 0 - g 1 0|)
    let eₙ := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))
    let L := ENNReal.ofReal r * Section3.section3SupNorm N (fderiv ℝ V) +
      ENNReal.ofReal (r ^ (1 + (β : ℝ))) * Section3.section3HolderSeminorm β N (fderiv ℝ V)
    L ≤ ENNReal.ofReal C₁ *
        (Section3.section3AverageL2 N₂ (fun x => u.val.fst x - (g 0 0 + g 1 0) / 2) +
          J + ENNReal.ofReal (r ^ (β : ℝ)) * G) ∧
    L ≤ ENNReal.ofReal C₂ *
        (Section3.section3AverageL2 N₂ (fun x => u.val.fst x - Section3.section3Mean N₂ u.val.fst) +
          J + ENNReal.ofReal (r ^ (β : ℝ)) * G +
          ENNReal.ofReal r * Section3.section3SupNorm N₂ (fun x => fderiv ℝ V x eₙ))

end PaperFormalization.Internal
