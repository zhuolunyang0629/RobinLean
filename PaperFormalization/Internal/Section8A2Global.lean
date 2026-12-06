module

public import PaperFormalization.Internal.Section8StatementsLocal
public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section5UHGapPaths
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Section 8, the vertical bound: the variable Theorem 3.1 for a given global `C¹` representative

Copy of `section8_s3cv_global_representative` (variable analogue of `section5_s3_global_representative`):
the variable Theorem 3.1 (`A52.s8_local_estimates_statement`, hypothesis) produces a `C¹` representative `w` on the doubled patch; it
agrees there with the given `C¹` representative `V`, so the patch norms coincide. The first-estimate centre is the
Robin-weighted value `cΓ`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3 PaperFormalization.Internal.A52

/-- The variable Theorem 3.1 for a given global `C¹` representative `V` of the variable local solution. -/
theorem section8_a2v_global_representative (hT31 : s8_local_estimates_statement)
    (hD : section3_dong27_laminate_statement)
    (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1)
    (γ₀ Λ R c₁ c₂ : ℝ) (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (ε : ℝ), 0 < ε → ε < R / 4 →
    ∀ (a : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    Section3.section3_graph_geometry R c₁ c₂ h →
    ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
      (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R h 0 R →
    ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
      (V : EuclideanSpace ℝ (Fin n) → ℝ),
    s8FaceBonding R γ₀ Λ Γ →
    (∀ i, Section3.section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
    ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
    V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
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
          (Section3.section3AverageL2 N₂ (fun x => u.val.fst x -
            ((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) / (ε + Γ 0 0 + Γ 1 0)) +
            J + ENNReal.ofReal (r ^ (β : ℝ)) * G) ∧
      L ≤ ENNReal.ofReal C₂ *
          (Section3.section3AverageL2 N₂ (fun x => u.val.fst x - Section3.section3Mean N₂ u.val.fst) +
            J + ENNReal.ofReal (r ^ (β : ℝ)) * G +
            ENNReal.ofReal r * Section3.section3SupNorm N₂ (fun x => fderiv ℝ V x eₙ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hS3⟩ := hT31 hD n hn β hβ hβ1 γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro ε hε hεR a Q h hg W hb hl hW Γ g u V hΓ hgH hrob hV hVu x₀ hx₀ ξ r hlegal N N₂ S G J eₙ L
  obtain ⟨W', hW', hb', hl', hS⟩ := hS3 ε hε hεR a Q h hg
  have hWW : W' = W := TopologicalSpace.Opens.ext (hW'.trans hW.symm)
  subst hWW
  obtain ⟨w, hw1, hw2, hw3⟩ := hS Γ g u hΓ hgH hrob x₀ hx₀ hlegal
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hg.1 i).2.2.continuousOn
  have hN₂o : IsOpen N₂ := section5_sg_gapSet_isOpen _ a Q ε R h hhc ξ (2 * r)
  have hNN₂ : N ⊆ N₂ := by
    rintro x ⟨h0, h1, h2, h3, h4⟩
    have hr0 : 0 ≤ r := by
      show 0 ≤ Real.sqrt (ε + ‖ξ‖ ^ 2) / 4
      positivity
    exact ⟨h0, h1, h2, h3, by linarith⟩
  have hVu₂ : V =ᵐ[volume.restrict N₂] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (section5_sg_gapSet_subset _ a Q ε R h ξ (2 * r)) hVu
  have hae : V =ᵐ[volume.restrict N₂] w := hVu₂.trans hw2.symm
  have hfd := section5_sg_fderiv_eq_of_ae_eq hN₂o
    (hV.continuousOn.mono (section5_sg_gapSet_subset _ a Q ε R h ξ (2 * r))) hw1.continuousOn hae
  have hsup : section3SupNorm N (fderiv ℝ V) = section3SupNorm N (fderiv ℝ w) :=
    section5_sg_supNorm_congr fun x hx => hfd x (hNN₂ hx)
  have hhol : section3HolderSeminorm β N (fderiv ℝ V) = section3HolderSeminorm β N (fderiv ℝ w) :=
    section5_sg_holderSeminorm_congr β fun x hx => hfd x (hNN₂ hx)
  have hsupn : section3SupNorm N₂ (fun x => fderiv ℝ V x eₙ) =
      section3SupNorm N₂ (fun x => fderiv ℝ w x eₙ) :=
    section5_sg_supNorm_congr fun x hx => by rw [hfd x hx]
  have hLeq : L = ENNReal.ofReal r * section3SupNorm N (fderiv ℝ w) +
      ENNReal.ofReal (r ^ (1 + (β : ℝ))) * section3HolderSeminorm β N (fderiv ℝ w) := by
    simp only [L]
    rw [hsup, hhol]
  obtain ⟨h1, h2⟩ := hw3
  refine ⟨?_, ?_⟩
  · rw [hLeq]
    exact h1
  · rw [hLeq, hsupn]
    exact h2

end PaperFormalization.Internal

end
