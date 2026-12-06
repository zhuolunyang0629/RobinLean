module

public import PaperFormalization.Internal.Section3Dong27Statement
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section3Mean
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3DatumPatch
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Section 3 root (conditional), statements

Proof-free proposition definitions:

* `section3_local_estimates_of_dong27_statement`: the Dong premise implies the frozen root
  `section3_local_estimates`.
* `section3_local_estimates_root_mean_input` is the body of the mean control statement
  (`section3_mean_control_statement`), under a distinct name: the mean control is proved
  separately, and the root uses it here only as an explicit hypothesis. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Theorem 3.1 conditional on the Dong premise. -/
@[expose] def section3_local_estimates_of_dong27_statement : Prop :=
  section3_dong27_laminate_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 1) (γ₀ R c₁ c₂ : ℝ) (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂),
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

/-- The body of `section3_mean_control_statement` (Appendix A), copied. On an admissible patch, the distance between the mean of u on N₂ and the origin datum
centre is bounded by `C (1 + γ)` times the right side of the second estimate. -/
@[expose] def section3_local_estimates_root_mean_input : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (γ₀ R c₁ c₂ : ℝ), 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (γ ε : ℝ), γ₀ ≤ γ → 0 < ε → ε < R / 4 →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
  ∀ x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h 0 (R / 2),
    let ξ := (Q (x₀ - a)).fst
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let N := section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ r
    let N₂ := section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ (2 * r)
    let S := section3DatumPatch R ξ (4 * r)
    let G := section3HolderSeminorm β S (g 0) + section3HolderSeminorm β S (g 1)
    let J := ENNReal.ofReal (r * |g 0 0 - g 1 0|)
    let eₙ := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))
    ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 v N₂ → v =ᵐ[volume.restrict N₂] u.val.fst →
      section3SupNorm N (fderiv ℝ v) < (∞ : ℝ≥0∞) →
      ENNReal.ofReal |section3Mean N₂ u.val.fst - (g 0 0 + g 1 0) / 2| ≤
        ENNReal.ofReal (C * (1 + γ)) *
          (section3AverageL2 N₂ (fun x => u.val.fst x - section3Mean N₂ u.val.fst) +
            J + ENNReal.ofReal (r ^ (β : ℝ)) * G +
            ENNReal.ofReal r * section3SupNorm N₂ (fun x => fderiv ℝ v x eₙ))

end PaperFormalization.Internal

end
