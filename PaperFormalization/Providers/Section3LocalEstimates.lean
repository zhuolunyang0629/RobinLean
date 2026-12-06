module

public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section3Mean
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3DatumPatch
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Internal.Section3LocalEstimatesRootFinal
import PaperFormalization.External.Dong27Laminate

/-!
# Theorem 3.1: proof provider (conditional on Dong Cor. 2.7)

Proof of the frozen theorem
`PaperFormalization.Section3.section3_local_estimates` by the internal theorem `Internal.section3_local_estimates_of_dong27`
(the vertical-flattening route) applied to the External input `External.Dong27Laminate`.
Only this module imports the External module.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff
open PaperFormalization
open PaperFormalization.Section3

namespace PaperFormalization.Providers

theorem section3_local_estimates_result
    (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0)
    (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (γ₀ R c₁ c₂ : ℝ)
    (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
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
                              section3SupNorm N₂ (fun x => fderiv ℝ v x eₙ)) :=
  Internal.section3_local_estimates_of_dong27 External.Dong27Laminate
    n hn β hβ_pos hβ_lt γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂

end PaperFormalization.Providers

end
